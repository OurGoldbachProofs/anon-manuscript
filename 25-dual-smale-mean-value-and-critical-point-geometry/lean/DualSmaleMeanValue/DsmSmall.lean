module
public import DualSmaleMeanValue.DsmSupport
public import DualSmaleMeanValue.DsmSparse

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
noncomputable section
open Polynomial Complex
open scoped ComplexConjugate
namespace DualSmaleMeanValue

lemma scaled_low (w : ℂ) :
    scaled 1 w = (3-w)/2 ∧ scaled 2 w = (6-4*w+w^2)/3 := by
  by_cases e : w = 0
  · subst w; norm_num [scaled,diag_zero]
  have h := diag_identity 1 w
  have k := diag_identity 2 w
  unfold scaled
  norm_num at h k ⊢
  constructor
  · apply mul_left_cancel₀ (pow_ne_zero 2 e)
    linear_combination h / 2
  · apply mul_left_cancel₀ (pow_ne_zero 2 e)
    linear_combination k / 3

lemma unit_re {w : ℂ} (hw : ‖w‖ ≤ 1) (he : w ≠ 1) : w.re < 1 := by
  have h := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr he)) 2
  rw [Complex.sq_norm,normSq_sub, map_one, map_one, mul_one,normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg w]

lemma low_gap {n : ℕ} (hn : n = 1 ∨ n = 2) (w : ℂ) (hw : ‖w‖ ≤ 1) (he : w ≠ 1) :
    1 < (scaled n w).re := by
  have h := unit_re hw he
  rcases hn with rfl | rfl
  · rw [(scaled_low w).1]
    norm_num [div_re,normSq_apply]
    linarith
  · have e : w.re*w.re + w.im*w.im ≤ 1 := by
      rw [← normSq_apply, normSq_eq_norm_sq]
      nlinarith [norm_nonneg w]
    rw [(scaled_low w).2, sq]
    norm_num [div_re,normSq_apply]
    nlinarith [sq_pos_of_pos (sub_pos.mpr h)]

theorem low_degree {P : ℂ[X]} {d : ℕ} (h : Normal P d) (hd : 2 ≤ d) (hu : d ≤ 4) :
    Sharp P d := by
  by_cases he : d = 2
  · subst d; exact quadratic h
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, d = n+2 := ⟨d-2,by omega⟩
  obtain ⟨z,hz,hmin⟩ := h.nearest hd
  apply disk_test (b:=0) (ρ:=1) h (by omega) hz (by simp) one_ne_zero
  · intro a ha
    rw [sub_zero,div_one,norm_div]
    exact (div_le_one (norm_pos_iff.mpr (h.crit_ne ha))).mpr (hmin a ha)
  · intro w hw he'
    rw [one_mul,zero_add]
    exact low_gap (by omega) w hw he'

theorem trinomial (a b : ℂ) (hb : b ≠ 0) {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    Sharp (tri a b m k) (m+k+1) := by
  by_cases h : 3 ≤ m+k
  · exact Or.inl (tri_strict a b hb hm hk h)
  exact low_degree (tri_normal a b hb hm hk) (by omega) (by omega)

theorem binomial (b : ℂ) (hb : b ≠ 0) {d : ℕ} (hd : 2 ≤ d) :
    Sharp (X + C b * X^d) d := by
  rcases hd.eq_or_lt with h | h
  · subst d
    apply quadratic
    refine ⟨?_,by simp,by simp⟩
    rw [natDegree_add_eq_right_of_natDegree_lt,natDegree_C_mul hb,natDegree_X_pow]
    rw [natDegree_C_mul hb,natDegree_X_pow,natDegree_X]; decide
  have ht := trinomial 0 b hb (m:=1) (k:=d-2) (by decide) (by omega)
  simpa [tri, show 1+(d-2)+1 = d by omega] using ht

#print axioms scaled_low
#print axioms unit_re
#print axioms low_gap
#print axioms low_degree
#print axioms trinomial
#print axioms binomial

end DualSmaleMeanValue
