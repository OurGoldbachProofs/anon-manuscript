module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import Mathlib.NumberTheory.NumberField.Discriminant.Different

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

namespace GRHSynthesisV2.Biquad
noncomputable section
open NumberField Ideal IntermediateField
open scoped Classical

local notation "𝔭" p => (span {(p : ℤ)} : Ideal ℤ)

variable (K : Type*) [Field K] [NumberField K] (A B : IntermediateField ℚ K)

theorem galois [IsGalois ℚ A] [IsGalois ℚ B] (ht : A ⊔ B = ⊤) : IsGalois ℚ K := by
  have : Normal ℚ (⊤ : IntermediateField ℚ K) := ht ▸ normal_sup ℚ K A B
  have : Normal ℚ K := Normal.of_equiv_equiv (f := RingEquiv.refl ℚ)
    (g := (topEquiv (F := ℚ) (E := K)).toRingEquiv) rfl
  exact {}

variable (p : ℕ) [hp : Fact p.Prime]

/-- The Frobenius test in the quotient by any prime above p. -/
theorem inertia_dvd_iff [IsGalois ℚ K] (P : Ideal (𝓞 K))
    [P.IsMaximal] [P.LiesOver (𝔭 p)] (n : ℕ) :
    (𝔭 p).inertiaDegIn (𝓞 K) ∣ n ↔
      ∀ x : 𝓞 K, Ideal.Quotient.mk P x ^ (p ^ n) = Ideal.Quotient.mk P x := by
  let : Field (ℤ ⧸ (𝔭 p)) := Ideal.Quotient.field _
  let : Field (𝓞 K ⧸ P) := Ideal.Quotient.field _
  have hcard : Nat.card (ℤ ⧸ (𝔭 p)) = p := by rw [← absNorm_eq_natCard]; simp
  have : Finite (ℤ ⧸ (𝔭 p)) := Nat.finite_of_card_ne_zero (by rw [hcard]; exact hp.out.ne_zero)
  let : Fintype (ℤ ⧸ (𝔭 p)) := Fintype.ofFinite _
  have : Finite (𝓞 K ⧸ P) := Nat.finite_of_card_ne_zero (by
    rw [← absNorm_eq_natCard, ← pow_inertiaDeg p]; exact pow_ne_zero _ hp.out.ne_zero)
  rw [inertiaDegIn_eq_inertiaDeg (𝔭 p) P Gal(K/ℚ), inertiaDeg_eq_of_isMaximal (𝔭 p),
    ← FiniteField.orderOf_frobeniusAlgHom,orderOf_dvd_iff_pow_eq_one,DFunLike.ext_iff,
    (Ideal.Quotient.mk_surjective (I := P)).forall]
  rw [Nat.card_eq_fintype_card] at hcard
  simp only [AlgHom.coe_pow,FiniteField.coe_frobeniusAlgHom,pow_iterate,hcard,AlgHom.one_apply]

theorem ramification_one [IsGalois ℚ K] :
    (𝔭 p).ramificationIdxIn (𝓞 K) = 1 ↔ ¬p ∣ (discr K).natAbs := by
  rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs,
    not_dvd_discr_iff_forall_liesOver K (𝓞 K) (Nat.prime_iff_prime_int.mp hp.out)]
  constructor
  · intro h P _ _
    rwa [← Ideal.ramificationIdx_eq_one_iff,← ramificationIdxIn_eq_ramificationIdx (𝔭 p) P Gal(K/ℚ)]
  · intro h
    obtain ⟨P,hP,hl⟩ := exists_maximal_ideal_liesOver_of_isIntegral (𝔭 p) (S := 𝓞 K)
    rw [ramificationIdxIn_eq_ramificationIdx (𝔭 p) P Gal(K/ℚ),Ideal.ramificationIdx_eq_one_iff]
    exact h P hP hl

theorem relative_degrees [IsGalois ℚ K] [IsGalois ℚ A] [IsGalois A K]
    (h : Module.finrank A K = 2) :
    (𝔭 p).inertiaDegIn (𝓞 A) ∣ (𝔭 p).inertiaDegIn (𝓞 K) ∧
    (𝔭 p).ramificationIdxIn (𝓞 K) ∣ (𝔭 p).ramificationIdxIn (𝓞 A) * 2 := by
  obtain ⟨P,_,_⟩ := exists_maximal_ideal_liesOver_of_isIntegral (𝔭 p) (S := 𝓞 A)
  have hP := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn P (𝓞 K) Gal(K/A)
  rw [IsGaloisGroup.card_eq_finrank Gal(K/A) A K,h] at hP
  rw [← inertiaDegIn_mul_inertiaDegIn (𝔭 p) P Gal(A/ℚ) (𝓞 K) Gal(K/ℚ) Gal(K/A),
    ← ramificationIdxIn_mul_ramificationIdxIn (p := 𝔭 p) P Gal(A/ℚ) (𝓞 K) Gal(K/ℚ) Gal(K/A)]
  exact ⟨dvd_mul_right _ _,mul_dvd_mul_left _ (by rw [← hP]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)⟩

/-- Transfer a fixed-power condition on a residue field through a subfield. -/
theorem fixed_from_subfield [IsGalois ℚ A] (P : Ideal (𝓞 K))
    [P.IsMaximal] [P.LiesOver (𝔭 p)] {n : ℕ} (hd : (𝔭 p).inertiaDegIn (𝓞 A) ∣ n)
    (x : 𝓞 A) :
    Ideal.Quotient.mk P (algebraMap (𝓞 A) (𝓞 K) x) ^ (p ^ n) =
      Ideal.Quotient.mk P (algebraMap (𝓞 A) (𝓞 K) x) := by
  have := Ideal.LiesOver.tower_bot P (P.under (𝓞 A)) (𝔭 p)
  have := Ideal.IsMaximal.under (𝓞 A) P
  have h := (inertia_dvd_iff A p (P.under (𝓞 A)) n).mp hd x
  rwa [← map_pow, Ideal.Quotient.eq, Ideal.mem_under, map_sub, map_pow,
    ← Ideal.Quotient.eq, map_pow] at h

/-- Coprime differents ensure that reduction of the two rings of integers
generates the full residue ring, including over every ramified prime. -/
theorem inertia_lcm [IsGalois ℚ K] [IsGalois ℚ A] [IsGalois ℚ B]
    (ht : A ⊔ B = ⊤) (hc : IsCoprime (discr A) (discr B)) :
    (𝔭 p).inertiaDegIn (𝓞 K) ∣
      ((𝔭 p).inertiaDegIn (𝓞 A)).lcm ((𝔭 p).inertiaDegIn (𝓞 B)) := by
  let n := ((𝔭 p).inertiaDegIn (𝓞 A)).lcm ((𝔭 p).inertiaDegIn (𝓞 B))
  obtain ⟨P,_,hl⟩ := exists_maximal_ideal_liesOver_of_isIntegral (𝔭 p) (S := 𝓞 K)
  have : CharP (𝓞 K ⧸ P) p := by
    apply (CharP.charP_iff_prime_eq_zero hp.out).mpr
    rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]
    have hx : (p : ℤ) ∈ P.under ℤ := hl.1 ▸ Ideal.mem_span_singleton_self _
    simpa [Ideal.mem_under] using hx
  let φ := (Ideal.Quotient.mk P).toIntAlgHom
  let ψ := (iterateFrobenius (𝓞 K ⧸ P) p n).toIntAlgHom.comp φ
  have htop := IsDedekindDomain.range_sup_range_eq_top_of_isCoprime_differentIdeal
    ℤ (𝓞 K) (𝓞 A) (𝓞 B) (linearDisjoint_of_isGalois_isCoprime_discr K A B hc)
      (by simp [← sup_toSubalgebra_of_left, ht]) (isCoprime_differentIdeal_of_isCoprime_discr K hc)
  suffices h : ψ = φ from (inertia_dvd_iff K p P n).mpr (fun x => DFunLike.congr_fun h x)
  rw [← AlgHom.equalizer_eq_top, ← top_le_iff, ← htop, sup_le_iff]
  constructor
  · rintro _ ⟨x,rfl⟩
    exact fixed_from_subfield K A p P (Nat.dvd_lcm_left _ _) x
  · rintro _ ⟨x,rfl⟩
    exact fixed_from_subfield K B p P (Nat.dvd_lcm_right _ _) x

theorem relative_ramification [IsGalois ℚ K] [IsGalois ℚ A] [IsGalois ℚ B]
    (ha : Module.finrank ℚ A = 2) (hb : Module.finrank ℚ B = 2)
    (ht : A ⊔ B = ⊤) (hc : IsCoprime (discr A) (discr B)) :
    (𝔭 p).ramificationIdxIn (𝓞 K) =
      if p ∣ (discr A).natAbs * (discr B).natAbs then 2 else 1 := by
  have hj := linearDisjoint_of_isGalois_isCoprime_discr K A B hc
  have h := ramification_one K p
  rw [natAbs_discr_eq_natAbs_discr_pow_mul_natAbs_discr_pow K A B hj ht
      (isCoprime_differentIdeal_of_isCoprime_discr K hc), ha, hb, ← mul_pow,
    pow_two, hp.out.dvd_mul, or_self] at h
  split
  · next hd =>
    have : IsGalois A K := IsGalois.sup_right B A (by rw [sup_comm]; exact ht)
    have : IsGalois B K := IsGalois.sup_right A B ht
    have hh : (𝔭 p).ramificationIdxIn (𝓞 K) ∣ 2 := by
      by_cases hA : p ∣ (discr A).natAbs
      · have hB := hp.out.coprime_iff_not_dvd.mp
          ((Int.isCoprime_iff_nat_coprime.mp hc).of_dvd_left hA)
        have h₂ := (relative_degrees K B p ((hj.finrank_right_eq_finrank ht).trans ha)).2
        rwa [(ramification_one B p).mpr hB, one_mul] at h₂
      · have h₁ := (relative_degrees K A p ((hj.finrank_left_eq_finrank ht).trans hb)).2
        rwa [(ramification_one A p).mpr hA, one_mul] at h₁
    exact (Nat.dvd_prime Nat.prime_two |>.mp hh).resolve_left fun e => h.mp e hd
  · exact h.mpr ‹_›

end
end GRHSynthesisV2.Biquad
