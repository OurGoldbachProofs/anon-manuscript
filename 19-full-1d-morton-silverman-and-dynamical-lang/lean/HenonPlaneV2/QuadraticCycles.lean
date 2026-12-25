import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace QuadraticCycles

/-- At a prime dividing N, simultaneous nonintegrality forces the two
maximal denominators to have exponents in the ratio 2:1. -/
theorem denominator {u v e : ℤ} (he : 0 < e)
    (hv : 0 ≤ v) (hu : 0 ≤ u)
    (h₁ : 0 < v → 2*v ≤ u) (h₂ : 0 < u → u ≤ 2*v)
    (h₃ : 0 < u → 2*u ≤ v + e) (h₄ : 0 < v → v + e ≤ 2*u) :
    (u = 0 ∧ v = 0) ∨ (u = 2*v ∧ e = 3*v ∧ v > 0 ∧ u < e) := by omega

theorem rigid {U V a : ℝ} (hu : 0 ≤ U) (ha : a < 1)
    (h₁ : U ≤ max V (a*U)) (h₂ : V ≤ a * max V U) : U = 0 ∧ V ≤ 0 := by
  rcases le_total V U with h | h
  · rw [max_eq_right h] at h₂
    have hz : U = 0 := by
      by_contra! hne
      have h' : a * U < U := mul_lt_of_lt_one_left (lt_of_le_of_ne hu (Ne.symm hne)) ha
      exact (not_le.mpr (max_lt (h₂.trans_lt h') h')) h₁
    exact ⟨hz,h.trans hz.le⟩
  · rw [max_eq_left h] at h₂
    have hv : V ≤ 0 := le_of_not_gt (fun hv =>
      (not_le.mpr (mul_lt_of_lt_one_left hv ha)) h₂)
    exact ⟨le_antisymm (h.trans hv) hu,hv⟩

/-- The small error left after subtracting the nearest branch is exactly
divisible by the scale. A strict bound makes it zero. -/
theorem roundOff {N x y : ℤ} (hN : 0 < N) (he : x = N*y)
    (h₁ : -N < x) (h₂ : x < N) : x = 0 ∧ y = 0 := by
  have h : y = 0 := by
    rcases lt_trichotomy y 0 with h | h | h
    · have hm := mul_le_mul_of_nonneg_left (show y ≤ -1 by omega) hN.le
      rw [mul_neg_one] at hm
      omega
    · exact h
    · have hm := mul_le_mul_of_nonneg_left (show 1 ≤ y by omega) hN.le
      rw [mul_one] at hm
      omega
  exact ⟨by rw [he,h,mul_zero],h⟩

theorem remoteBranch {B a u v i j : ℤ} (hB : 56 ≤ B) (hi : i = 0 ∨ i = 1)
    (hj : j = 0 ∨ j = 1) (h₁ : u - 2*v = -i) (h₂ : v - 2*u = B*a-j)
    (h₃ : u^2 ≤ 7*B) : a = 0 := by
  have hlt : 3 * u < 2 * B - 3 ∧ -(2 * B - 3) < 3 * u := by
    have hpos : 0 < (2*B-3)^2 - 9*(7*B) := by
      nlinarith only [hB, sq_nonneg (B-56)]
    constructor
    · by_contra! hh
      have hmul := mul_self_le_mul_self (by omega : 0 ≤ 2*B-3) hh
      nlinarith only [hmul,h₃,hpos]
    · by_contra! hh
      have hmul := mul_self_le_mul_self (by omega : 0 ≤ 2*B-3) (by omega : 2*B-3 ≤ -(3*u))
      nlinarith only [hmul,h₃,hpos]
  rcases lt_trichotomy a 0 with ha | ha | ha
  · have hx := mul_le_mul_of_nonneg_left (by omega : a ≤ -1) (by omega : 0 ≤ B)
    rw [mul_neg_one] at hx
    omega
  · exact ha
  · have hx := mul_le_mul_of_nonneg_left (by omega : 1 ≤ a) (by omega : 0 ≤ B)
    rw [mul_one] at hx
    omega

#print axioms denominator
#print axioms rigid
#print axioms roundOff
#print axioms remoteBranch
end QuadraticCycles
