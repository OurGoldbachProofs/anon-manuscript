module
public import LehmerHedgehogAndHankelSystems.LhhCapacity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace LehmerHedgehogAndHankelSystems

open Polynomial

lemma mirror_unit {A : ℤ[X]} (h : IsUnit A) : IsUnit A.mirror := by
  obtain ⟨a,ha,rfl⟩ := Polynomial.isUnit_iff.mp h
  rw [mirror_C]
  exact ha.map C

lemma mirror_irreducible {P : ℤ[X]} (hi : Irreducible P) : Irreducible P.mirror := by
  constructor
  · intro h
    apply hi.not_isUnit
    simpa only [mirror_mirror] using mirror_unit h
  · intro A B e
    have em := congrArg mirror e
    rw [mirror_mirror, mirror_mul_of_domain] at em
    rcases hi.isUnit_or_isUnit em with ha | hb
    · left; simpa only [mirror_mirror] using mirror_unit ha
    · right; simpa only [mirror_mirror] using mirror_unit hb

lemma reverse_data {P : ℤ[X]} (h0 : P.coeff 0 ≠ 0) (hi : Irreducible P) :
    Irreducible P.reverse ∧ P.reverse.natDegree = P.natDegree := by
  have e : P.mirror = P.reverse := by
    rw [mirror, natTrailingDegree_eq_zero.mpr (Or.inr h0), pow_zero, mul_one]
  rw [← e, mirror_natDegree]
  exact ⟨mirror_irreducible hi, rfl⟩

lemma reverse_zero_iff (P : ℤ[X]) {z : ℂ} (hz : z ≠ 0) :
    aeval z⁻¹ P.reverse = 0 ↔ aeval z P = 0 := by
  let _ := invertibleOfNonzero hz
  simpa only [aeval_def, invOf_eq_inv] using
    eval₂_reverse_eq_zero_iff (algebraMap ℤ ℂ) z P

lemma large_irreducible_constant {P : ℤ[X]} (hm : P.Monic) (hi : Irreducible P)
    (hd : 1 < P.natDegree) : P.coeff 0 ≠ 0 := by
  intro h
  have e := eq_of_monic_of_associated monic_X hm
    (irreducible_X.associated_of_dvd hi (X_dvd_iff.mpr h))
  rw [← e, natDegree_X] at hd
  exact lt_irrefl _ hd

lemma large_wandering {P : ℤ[X]} (hm : P.Monic) (hi : Irreducible P)
    (hd : 1 < P.natDegree) (hn : ∀ n : ℕ, 0 < n → P ≠ cyclotomic n ℤ) :
    HasWanderingRoot P.reverse := by
  have hp : 0 < (P.map (algebraMap ℤ ℂ)).natDegree := by
    rw [hm.natDegree_map]
    omega
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root _ (natDegree_pos_iff_degree_pos.mp hp).ne'
  rw [IsRoot, eval_map_algebraMap] at hz
  have h0 : z ≠ 0 := by
    rintro rfl
    rw [aeval_def, eval₂_at_zero] at hz
    exact large_irreducible_constant hm hi hd (by simpa using hz)
  refine ⟨z⁻¹, (reverse_zero_iff P h0).mpr hz, inv_ne_zero h0, ?_⟩
  intro n hpos he
  rw [inv_pow, inv_eq_one] at he
  have ho : 0 < orderOf z := Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one he) hpos
  have hu := IsPrimitiveRoot.orderOf z
  have dv := minpoly.isIntegrallyClosed_dvd (hu.isIntegral ho) hz
  rw [← cyclotomic_eq_minpoly hu ho] at dv
  exact hn _ ho (eq_of_monic_of_associated (cyclotomic.monic _ _) hm
    ((cyclotomic.irreducible ho).associated_of_dvd hi dv)).symm

/-- The Schinzel–Zassenhaus bound with only the two analytic estimates as inputs. -/
theorem schinzel_zassenhaus {cap : Set ℂ → ℝ} (hd : Dubinin cap) (hp : PolyaRadical cap)
    {P : ℤ[X]} (hm : P.Monic) (hi : Irreducible P) (hn : 1 < P.natDegree)
    (hc : ∀ n : ℕ, 0 < n → P ≠ cyclotomic n ℤ) :
    ∃ z : ℂ, aeval z P = 0 ∧ (2 : ℝ) ^ (1 / (4 * (P.natDegree : ℝ))) ≤ ‖z‖ := by
  obtain ⟨hir,he⟩ := reverse_data (large_irreducible_constant hm hi hn) hi
  have h0 : P.reverse.coeff 0 = 1 := (coeff_zero_reverse P).trans hm.leadingCoeff
  obtain ⟨w,hw,hb⟩ := reciprocal_house hd hp h0 hir (large_wandering hm hi hn hc)
  rw [he] at hb
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [aeval_def, eval₂_at_zero, h0, map_one] at hw
    exact one_ne_zero hw
  refine ⟨w⁻¹,(reverse_zero_iff P (inv_ne_zero hw0)).mp (by rwa [inv_inv]),?_⟩
  rw [one_div, Real.rpow_inv_le_iff_of_pos (by norm_num) (norm_nonneg _)
    (by have : 0 < P.natDegree := by omega
        positivity), ← Nat.cast_ofNat (R := ℝ) (n := 4), ← Nat.cast_mul, Real.rpow_natCast]
  exact hb

#print axioms mirror_unit
#print axioms mirror_irreducible
#print axioms reverse_data
#print axioms reverse_zero_iff
#print axioms large_irreducible_constant
#print axioms large_wandering
#print axioms schinzel_zassenhaus

end LehmerHedgehogAndHankelSystems

