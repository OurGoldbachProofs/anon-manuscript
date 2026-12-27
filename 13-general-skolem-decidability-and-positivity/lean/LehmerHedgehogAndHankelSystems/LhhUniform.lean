module
public import LehmerHedgehogAndHankelSystems.LhhResultant

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace LehmerHedgehogAndHankelSystems

open Polynomial

lemma binomial_bound (m p : ℕ) (z : ℂ) :
    ‖aeval z (X^(m*p) - (-1 : ℤ[X])^p)‖ ≤ 2 * max 1 ‖z‖ ^ (m*p) := by
  rw [_root_.map_sub, aeval_X_pow, _root_.map_pow, _root_.map_neg, map_one]
  apply (norm_sub_le _ _).trans
  rw [norm_pow, norm_pow, norm_neg, norm_one, one_pow, two_mul]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _)
    (one_le_pow₀ (le_max_left _ _))

lemma family_degree {m p : ℕ} (hm : 0 < m) {R : ℤ[X]} (hr : R.natDegree < m*p) :
    let P := (X^m+1)^p + (p : ℤ[X])^2 * R
    P.Monic ∧ P.natDegree = m*p := by
  have hdeg : ((X^m+1 : ℤ[X])^p).natDegree = m*p := by
    rw [natDegree_pow, ← C_1, natDegree_X_pow_add_C, Nat.mul_comm]
  have lt : ((p : ℤ[X])^2 * R).natDegree < ((X^m+1 : ℤ[X])^p).natDegree := by
    rw [hdeg]
    exact lt_of_le_of_lt (by rw [← map_natCast C, ← map_pow]; exact natDegree_C_mul_le _ _) hr
  have hu : (X^m+1 : ℤ[X]).Monic := by rw [← C_1]; exact monic_X_pow_add_C _ hm.ne'
  exact ⟨(hu.pow p).add_of_left (degree_lt_degree lt),
    (natDegree_add_eq_left_of_natDegree_lt lt).trans hdeg⟩

theorem prime_uniform {p m : ℕ} (hp : p.Prime) (hm : 0 < m)
    {P R : ℤ[X]} (hr : R.natDegree < m*p)
    (he : P = (X^m + 1)^p + (p : ℤ[X])^2 * R)
    (hn : ∀ z : ℂ, aeval z P = 0 → z^(m*p) ≠ (-1)^p) :
    (p : ℝ)^(p+2) ≤ (2 * measure P)^p := by
  obtain ⟨hmon,hdeg⟩ := family_degree hm hr
  rw [← he] at hmon hdeg
  have hl := binomial_lift hp m R
  rw [← he] at hl
  have hv := local_factor hmon hp hl (k := (p+2)*m) (by rw [hdeg, mul_assoc])
  have hne : ∀ z : ℂ, aeval z P = 0 → aeval z (X^(m*p) - (-1 : ℤ[X])^p) ≠ 0 := by
    intro z hz
    rw [_root_.map_sub, _root_.map_pow, _root_.map_pow, _root_.map_neg, map_one, aeval_X,
      sub_ne_zero]
    exact hn z hz
  have e := (res_lower hmon hne (p^((p+2)*m)) (by push_cast; exact hv)).trans
    (res_upper hmon (fun z _ => binomial_bound m p z))
  push_cast at e
  apply le_of_pow_le_pow_left₀ hm.ne' (pow_nonneg
    (mul_nonneg (by norm_num) (mapMahlerMeasure_nonneg _ _)) _)
  rw [← pow_mul, ← pow_mul, Nat.mul_comm p m, mul_pow]
  rwa [hdeg] at e

theorem triple_uniform {m : ℕ} (hm : 0 < m) {P R : ℤ[X]} (hr : R.natDegree < m*3)
    (he : P = (X^m + 1)^3 + 9 * R)
    (hn : ∀ z : ℂ, aeval z P = 0 → z^(m*3) ≠ -1) :
    243 ≤ 8 * measure P ^ 3 := by
  have h := prime_uniform (by decide : Nat.Prime 3) hm hr (P := P)
    (by norm_num; exact he) (by norm_num; exact hn)
  norm_num [mul_pow] at h
  exact h

#print axioms binomial_bound
#print axioms family_degree
#print axioms prime_uniform
#print axioms triple_uniform

end LehmerHedgehogAndHankelSystems

