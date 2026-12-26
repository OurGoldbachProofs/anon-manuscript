import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace InteriorMinors

/-- A Laplace term for a large minor splits into boundary words.
Some word is large both in cardinality and in average absolute value. -/
theorem largeWord {I : Type*} (t : Finset I) (size cost : I → ℝ) (L : ℝ)
    (hnn : ∀ i ∈ t, 0 ≤ cost i)
    (hL : 0 < L) (hs : 0 < ∑ i ∈ t, size i)
    (he : ∑ i ∈ t, cost i ≤ L * ∑ i ∈ t, size i) :
    ∃ j ∈ t, (∑ i ∈ t, size i) ≤ 2*t.card*size j ∧ cost j ≤ 2*L*size j := by
  by_contra bad
  have ht : 0 < t.card := by
    by_contra! hn
    have hz : t = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [hz] at hs
  let S := ∑ i ∈ t, size i
  have htr : 0 < (t.card:ℝ) := by exact_mod_cast ht
  have step (j : I) (hj : j ∈ t) :
      2*t.card*L*size j < t.card*cost j + L*S := by
    by_cases h : S ≤ 2*t.card*size j
    · have hc : 2*L*size j < cost j :=
        lt_of_not_ge (fun e => bad ⟨j,hj,h,e⟩)
      have b := mul_lt_mul_of_pos_left hc htr
      rw [show 2*t.card*L*size j = t.card*(2*L*size j) by ring]
      exact lt_of_lt_of_le b (le_add_of_nonneg_right (mul_pos hL hs).le)
    · have g := mul_lt_mul_of_pos_left (lt_of_not_ge h) hL
      rw [show 2*t.card*L*size j = L*(2*t.card*size j) by ring]
      exact lt_of_lt_of_le g (le_add_of_nonneg_left (mul_nonneg htr.le (hnn j hj)))
  have hsum := Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp ht) step
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul] at hsum
  have hp := mul_le_mul_of_nonneg_left he htr.le
  unfold S at hsum
  linarith only [hp, hsum]

/-- The two leading coefficients in the difference of squares equation
when a pair has opposite signs. -/
theorem reset {K : Type*} [Field K] {u w : K}
    (hu : u ≠ 0) (h : (u - -u)*w = -u) : 2*w = -1 := by
  apply mul_left_cancel₀ hu
  calc
    u * (2*w) = (u - -u)*w := by ring
    _ = -u := h
    _ = u * (-1) := by ring

/-- Three allowed sign words per six rows. Increasing the prefix by
18 and the suffix by 6 multiplies power times mass by 81/64. -/
theorem signGain (s r : ℕ) :
    64 * (2^(s+6) * (3^(r+4) : ℕ)) = 81 * (2^s * 3^r) * 2^12 := by
  rw [pow_add, pow_add]
  ring

theorem forkGain (m : ℕ) (hm : 4 ≤ m) : 2^3 < (2:ℕ)^m :=
  Nat.pow_lt_pow_right (by decide) (by omega)

#print axioms largeWord
#print axioms reset
#print axioms signGain
#print axioms forkGain
end InteriorMinors
