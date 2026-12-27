module
public import LehmerHedgehogAndHankelSystems.LhhLifting
public import LehmerHedgehogAndHankelSystems.LhhInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace LehmerHedgehogAndHankelSystems

open Polynomial

lemma res_product {P : ℤ[X]} (hm : P.Monic) (T : ℤ[X]) :
    (P.resultant T : ℂ) = ((P.aroots ℂ).map fun z => aeval z T).prod := by
  let φ := algebraMap ℤ ℂ
  change φ (P.resultant T) = _
  rw [← resultant_map_map, ← hm.natDegree_map φ,
    resultant_eq_prod_eval _ _ _ natDegree_map_le (IsAlgClosed.splits _),
    (hm.map φ).leadingCoeff, one_pow, one_mul]
  simp only [aroots_def, φ, eval_map_algebraMap]

lemma aroots_card {P : ℤ[X]} (hm : P.Monic) :
    (P.aroots ℂ).card = P.natDegree := by
  rw [aroots_def, ← (IsAlgClosed.splits _).natDegree_eq_card_roots, hm.natDegree_map]

lemma resultant_congruent_power {P T : ℤ[X]} (hm : P.Monic) {p : ℕ}
    (hp : p.Prime) (hl : LiftAt P T p) :
    (p : ℤ)^((p+2) * P.natDegree) ∣ P.resultant T ^ p := by
  obtain ⟨B,hb⟩ := lifted_power hp hl
  refine ⟨P.resultant B, ?_⟩
  apply Int.cast_injective (α := ℂ)
  rw [Int.cast_mul, Int.cast_pow, Int.cast_pow, Int.cast_natCast, res_product hm,
    res_product hm, ← Multiset.prod_map_pow]
  have he : ((P.aroots ℂ).map fun z => aeval z T ^ p) =
      ((P.aroots ℂ).map fun z => (p : ℂ)^(p+2) * aeval z B) :=
    Multiset.map_congr rfl (fun z hz => hb z (mem_aroots.mp hz).2)
  rw [he, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
      aroots_card hm, pow_mul]

lemma local_factor {P T : ℤ[X]} (hm : P.Monic) {p k : ℕ}
    (hp : p.Prime) (hl : LiftAt P T p) (hk : k*p ≤ (p+2)*P.natDegree) :
    (p : ℤ)^k ∣ P.resultant T := by
  have h := Int.natAbs_dvd_natAbs.mpr (resultant_congruent_power hm hp hl)
  rw [Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_pow] at h
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast,
    ← Nat.pow_dvd_pow_iff hp.ne_zero, ← pow_mul]
  exact (pow_dvd_pow p hk).trans h

theorem simultaneous_lift {P T : ℤ[X]} (hm : P.Monic) (S : Finset ℕ) (k : ℕ → ℕ)
    (hs : ∀ p ∈ S, p.Prime)
    (hl : ∀ p ∈ S, LiftAt P T p) (hk : ∀ p ∈ S, k p*p ≤ (p+2)*P.natDegree) :
    (∏ p ∈ S, (p : ℤ)^k p) ∣ P.resultant T := by
  apply Finset.prod_dvd_of_coprime _ (fun p h => local_factor hm (hs p h) (hl p h) (hk p h))
  intro p h q h' hne
  change IsCoprime ((p : ℤ)^k p) ((q : ℤ)^k q)
  exact_mod_cast (((Nat.coprime_primes (hs p h) (hs q h')).mpr hne).pow (k p) (k q)).isCoprime

lemma res_norm {P : ℤ[X]} (hm : P.Monic) (T : ℤ[X]) :
    |(P.resultant T : ℝ)| = ((P.aroots ℂ).map fun z => ‖aeval z T‖).prod := by
  rw [← Complex.norm_intCast, res_product hm]
  exact (map_multiset_prod (normHom : ℂ →*₀ ℝ) _).trans
    (congrArg Multiset.prod (Multiset.map_map _ _ _))

lemma res_lower {P T : ℤ[X]} (hm : P.Monic) (hn : ∀ z : ℂ, aeval z P = 0 → aeval z T ≠ 0)
    (D : ℕ) (hd : (D : ℤ) ∣ P.resultant T) :
    (D : ℝ) ≤ |(P.resultant T : ℝ)| := by
  have h : (P.resultant T : ℂ) ≠ 0 := by
    rw [res_product hm]
    apply Multiset.prod_ne_zero
    intro hz
    obtain ⟨z,hz,he⟩ := Multiset.mem_map.mp hz
    exact hn z (mem_aroots.mp hz).2 he
  have ne : P.resultant T ≠ 0 := by exact_mod_cast h
  have hd' := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_natCast] at hd'
  have e := Nat.le_of_dvd (Int.natAbs_pos.mpr ne) hd'
  exact_mod_cast (show (D : ℤ) ≤ |P.resultant T| by
    rw [← Int.natCast_natAbs]
    exact_mod_cast e)

lemma res_upper {P T : ℤ[X]} (hm : P.Monic) {C : ℝ} {k : ℕ}
    (bound : ∀ z : ℂ, aeval z P = 0 → ‖aeval z T‖ ≤ C * (max 1 ‖z‖)^k) :
    |(P.resultant T : ℝ)| ≤ C^P.natDegree * measure P ^ k := by
  rw [res_norm hm]
  have h := Multiset.prod_map_le_prod_map₀ (s := P.aroots ℂ)
    (fun z => ‖aeval z T‖) (fun z => C * (max 1 ‖z‖)^k)
    (fun _ _ => norm_nonneg _) (fun z hz => bound z (mem_aroots.mp hz).2)
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, aroots_card hm,
    Multiset.prod_map_pow] at h
  rw [measure, mapMahlerMeasure_eq, mahlerMeasure_eq_leadingCoeff_mul_prod_roots,
    (hm.map _).leadingCoeff, norm_one, one_mul]
  exact h

theorem lifted_measure {P T : ℤ[X]} (hm : P.Monic) (S : Finset ℕ) (k : ℕ → ℕ)
    (hs : ∀ p ∈ S, p.Prime) (hl : ∀ p ∈ S, LiftAt P T p)
    (hk : ∀ p ∈ S, k p*p ≤ (p+2)*P.natDegree)
    (hn : ∀ z : ℂ, aeval z P = 0 → aeval z T ≠ 0)
    {C : ℝ} {m : ℕ} (bound : ∀ z : ℂ, aeval z P = 0 → ‖aeval z T‖ ≤ C * (max 1 ‖z‖)^m) :
    (∏ p ∈ S, (p : ℝ)^k p) ≤ C^P.natDegree * measure P ^ m := by
  have hd : ((∏ p ∈ S, p^k p : ℕ) : ℤ) ∣ P.resultant T := by
    push_cast
    exact simultaneous_lift hm S k hs hl hk
  have e := (res_lower hm hn _ hd).trans (res_upper hm bound)
  push_cast at e
  exact e

#print axioms res_product
#print axioms aroots_card
#print axioms resultant_congruent_power
#print axioms local_factor
#print axioms simultaneous_lift
#print axioms res_norm
#print axioms res_lower
#print axioms res_upper
#print axioms lifted_measure

end LehmerHedgehogAndHankelSystems

