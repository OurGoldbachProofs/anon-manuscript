module

/- The Frobenius classification uses the quadratic prime-ideal count of
GRHApex, and the grouped ideal Euler factors of GRHSynthesis (Apache-2.0). -/
public import GRHSynthesisV2.BiquadDegrees
public import GRHApex.ImaginaryQuadratic
public import GRHSynthesis.CyclotomicZeta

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

open GRHApex GRHDeep GRHSynthesis

variable (K : Type*) [Field K] [NumberField K] (A B : IntermediateField ℚ K)
  (p : ℕ) [hp : Fact p.Prime]

theorem inertia_one [IsGalois ℚ K] :
    (𝔭 p).inertiaDegIn (𝓞 K) = 1 ↔ (IQ.ideals K p).Nonempty := by
  constructor
  · intro h
    obtain ⟨P,_,_⟩ := exists_maximal_ideal_liesOver_of_isIntegral (𝔭 p) (S := 𝓞 K)
    refine ⟨P, show absNorm P = p from ?_⟩
    rw [← pow_inertiaDeg p, ← inertiaDegIn_eq_inertiaDeg (𝔭 p) P Gal(K/ℚ), h, pow_one]
  · rintro ⟨P,hP⟩
    change absNorm P = p at hP
    have hpr : P.IsPrime := Ideal.isPrime_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp
      (Ideal.irreducible_of_irreducible_absNorm (by rw [hP]; exact hp.out)))
    have : P.LiesOver (𝔭 p) := (Ideal.liesOver_span_iff hpr.ne_top
      (Nat.prime_iff_prime_int.mp hp.out)).mpr (by simpa [hP] using absNorm_mem P)
    rw [inertiaDegIn_eq_inertiaDeg (𝔭 p) P Gal(K/ℚ), ← Nat.pow_right_inj hp.out.one_lt,
      pow_one, pow_inertiaDeg,hP]

theorem quadratic_inertia [IsGalois ℚ K] (h : Module.finrank ℚ K = 2)
    (χ : DirichletCharacter ℂ (discr K).natAbs)
    (hχ : χ p = (primeSymbol (discr K) p : ℂ)) :
    (𝔭 p).inertiaDegIn (𝓞 K) = if χ p = -1 then 2 else 1 := by
  have hm := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn (𝔭 p) (𝓞 K) Gal(K/ℚ)
  rw [IsGaloisGroup.card_eq_finrank Gal(K/ℚ) ℚ K,h] at hm
  have hd : (𝔭 p).inertiaDegIn (𝓞 K) ∣ 2 := by
    rw [← hm]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have he : ((IQ.ideals K p).ncard : ℂ) = 1 + χ p := by
    rw [hχ]
    exact prime_ideal_count K h p hp.out
  have h1 : (𝔭 p).inertiaDegIn (𝓞 K) = 1 ↔ χ p ≠ -1 := by
    rw [inertia_one, ← Set.ncard_pos (IQ.finite_ideals K p),Nat.pos_iff_ne_zero,
      ← Nat.cast_ne_zero (R := ℂ), he, ne_eq, add_comm, add_eq_zero_iff_eq_neg]
  split
  · next hx => exact (Nat.dvd_prime Nat.prime_two |>.mp hd).resolve_left (fun e => h1.mp e hx)
  · exact h1.mpr ‹_›

theorem residue_degree [IsGalois ℚ K] [IsGalois ℚ A] [IsGalois ℚ B]
    (ha : Module.finrank ℚ A = 2) (hb : Module.finrank ℚ B = 2)
    (ht : A ⊔ B = ⊤) (hc : IsCoprime (discr A) (discr B))
    (χ : DirichletCharacter ℂ (discr A).natAbs)
    (ψ : DirichletCharacter ℂ (discr B).natAbs)
    (hχ : χ p = (primeSymbol (discr A) p : ℂ))
    (hψ : ψ p = (primeSymbol (discr B) p : ℂ)) :
    (𝔭 p).inertiaDegIn (𝓞 K) = if χ p = -1 ∨ ψ p = -1 then 2 else 1 := by
  have hj := linearDisjoint_of_isGalois_isCoprime_discr K A B hc
  have : IsGalois A K := IsGalois.sup_right B A (by rw [sup_comm]; exact ht)
  have : IsGalois B K := IsGalois.sup_right A B ht
  have h₁ := (relative_degrees K A p ((hj.finrank_left_eq_finrank ht).trans hb)).1
  have h₂ := (relative_degrees K B p ((hj.finrank_right_eq_finrank ht).trans ha)).1
  have h := dvd_antisymm (inertia_lcm K A B p ht hc) (Nat.lcm_dvd h₁ h₂)
  rw [h,quadratic_inertia A p ha χ hχ,quadratic_inertia B p hb ψ hψ]
  by_cases ha' : χ p = -1 <;> by_cases hb' : ψ p = -1 <;> simp [ha',hb']

theorem local_polynomial (a b z : ℂ) (g : ℕ)
    (ha : a = 0 ∨ a = 1 ∨ a = -1) (hb : b = 0 ∨ b = 1 ∨ b = -1)
    (hc : a = 0 → b ≠ 0)
    (hg : g * ((if a = 0 ∨ b = 0 then 2 else 1) *
      (if a = -1 ∨ b = -1 then 2 else 1)) = 4) :
    (1 - z ^ (if a = -1 ∨ b = -1 then (2:ℕ) else 1)) ^ g =
      (1-z)*(1-a*z)*(1-b*z)*(1-a*b*z) := by
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
    norm_num at hg ⊢
  all_goals
    first
    | exact (hc rfl rfl).elim
    | rw [show g = 1 by omega]; ring
    | rw [show g = 2 by omega]; ring
    | rw [show g = 4 by omega]; ring

theorem factor_pow [IsGalois ℚ K] (p : Nat.Primes) (s : ℂ) :
    idealFactor K p s =
      ((1 - ((p:ℂ)^(-s)) ^ (𝔭 p.val).inertiaDegIn (𝓞 K)) ^
        ((𝔭 p.val).primesOver (𝓞 K)).ncard)⁻¹ := by
  have : Fact p.val.Prime := ⟨p.property⟩
  unfold idealFactor
  rw [← Set.fintypeCard_eq_ncard, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun P _ => ?_
  have : P.val.IsPrime := P.property.1
  have : P.val.LiesOver (𝔭 p.val) := P.property.2
  rw [← pow_inertiaDeg p.val,← inertiaDegIn_eq_inertiaDeg (𝔭 p.val) P.val Gal(K/ℚ),
    Nat.cast_pow,← Complex.natCast_cpow_natCast_mul,Complex.cpow_nat_mul]

theorem values (d : ℤ) (p : ℕ) :
    (primeSymbol d p : ℂ) = 0 ∨ (primeSymbol d p : ℂ) = 1 ∨ (primeSymbol d p : ℂ) = -1 := by
  rw [primeSymbol]
  split
  · rcases ZMod.isQuadratic_χ₈ d with h|h|h <;> simp [h]
  · rcases jacobiSym.trichotomy d p with h|h|h <;> simp [h]

theorem degree (ha : Module.finrank ℚ A = 2) (hb : Module.finrank ℚ B = 2)
    (ht : A ⊔ B = ⊤) (hc : IsCoprime (discr A) (discr B)) :
    Module.finrank ℚ K = 4 := by
  have : Algebra.IsQuadraticExtension ℚ A := ⟨ha⟩
  have h := (linearDisjoint_of_isGalois_isCoprime_discr K A B hc).finrank_left_eq_finrank ht
  rw [← Module.finrank_mul_finrank ℚ A K,h,ha,hb]

/-- All primes, with the ramified factor retained. When one character
vanishes, this is the product of zeta with the *other* local factor. -/
theorem local_identity (ha : Module.finrank ℚ A = 2) (hb : Module.finrank ℚ B = 2)
    (ht : A ⊔ B = ⊤) (hc : IsCoprime (discr A) (discr B))
    (χ : DirichletCharacter ℂ (discr A).natAbs)
    (ψ : DirichletCharacter ℂ (discr B).natAbs)
    (p : Nat.Primes)
    (hχ : χ p = (primeSymbol (discr A) p : ℂ))
    (hψ : ψ p = (primeSymbol (discr B) p : ℂ)) (s : ℂ) :
    let z := (p:ℂ)^(-s)
    idealFactor K p s =
      (1-z)⁻¹ * (1-χ p*z)⁻¹ * (1-ψ p*z)⁻¹ * (1-χ p*ψ p*z)⁻¹ := by
  have : Algebra.IsQuadraticExtension ℚ A := ⟨ha⟩
  have : Algebra.IsQuadraticExtension ℚ B := ⟨hb⟩
  have : IsGalois ℚ K := galois K A B ht
  have : Fact p.val.Prime := ⟨p.property⟩
  have he := relative_ramification K A B p.val ha hb ht hc
  have hf := residue_degree K A B p.val ha hb ht hc χ ψ hχ hψ
  have hg := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn (𝔭 p.val) (𝓞 K) Gal(K/ℚ)
  have hz {d : ℕ} (θ : DirichletCharacter ℂ d) : p.val ∣ d ↔ θ p = 0 := by
    rw [MulChar.apply_eq_zero_iff,ZMod.isUnit_iff_coprime,p.property.coprime_iff_not_dvd,not_not]
  have hn : χ p = 0 → ψ p ≠ 0 := fun h => fun e =>
    p.property.coprime_iff_not_dvd.mp ((Int.isCoprime_iff_nat_coprime.mp hc).of_dvd_left
      ((hz χ).mpr h)) ((hz ψ).mpr e)
  rw [IsGaloisGroup.card_eq_finrank Gal(K/ℚ) ℚ K, degree K A B ha hb ht hc, he, hf] at hg
  simp only [p.property.dvd_mul, hz χ, hz ψ] at hg
  dsimp only
  rw [factor_pow, hf, local_polynomial (χ p) (ψ p) _ _ (by rw [hχ]; exact values _ _)
    (by rw [hψ]; exact values _ _) hn hg, mul_inv, mul_inv, mul_inv]

end
end GRHSynthesisV2.Biquad
