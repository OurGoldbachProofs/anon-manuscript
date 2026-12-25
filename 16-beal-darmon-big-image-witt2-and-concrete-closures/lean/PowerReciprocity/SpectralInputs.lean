import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace SpectralInputs

noncomputable def denom (u : ℝ) := 1 - 3*u^2 + 2*u^3

theorem identity (u : ℝ) :
    5 * denom u ^ 2 - 4 * (1 - 3*u^2) =
    5 * (denom u - 2/3)^2 + (4/9)*((30*u+6)*(u-2/5)^2 + 1/25) := by
  unfold denom
  ring

theorem strict (u : ℝ) (hu : 0 ≤ u) :
    4 * (1 - 3*u^2) < 5 * denom u ^ 2 := by
  rw [← sub_pos, identity]
  positivity

theorem infinityBound {u R : ℝ} (hu : 0 ≤ u)
    (h : Real.exp (12*R) * denom u ^ 2 = 64 * (1 - 3*u^2)) :
    Real.exp (12*R) < 80 := by
  have ha := strict u hu
  have hd : denom u ≠ 0 := by
    intro hz
    rw [hz] at ha h
    linarith
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (denom u))
  linarith

theorem infinityRatio {u R : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/2)
    (h : Real.exp (12*R) = 64 * (1 - 3*u^2) / denom u ^ 2) :
    Real.exp (12*R) < 80 := by
  have hd : 0 < denom u := by
    unfold denom
    nlinarith only [mul_nonneg hu (sq_nonneg u), mul_nonneg (sub_nonneg.mpr hu')
      (show (0 : ℝ) ≤ 1/2 + u by positivity)]
  exact infinityBound hu ((eq_div_iff (by positivity)).mp h)

section
variable {K : Type*} [Field K] [CharZero K]

/-- c is complex conjugation, s fixes the marking field and reverses i.
The norm-one condition comes from the proposed rational marking. -/
theorem fourthPower (c s : K ≃+* K) {i U t : K} (hi : i^2 = -1)
    (hc : c i = -i) (hs : s i = -i) (hU : s U = U)
    (hN : U * c U = 1) (hb : s (t^4) = t^4)
    (he : U^3 * (1-t) = i * (1+t)) :
    t^4 = 1 := by
  have h1 := congrArg s he
  rw [map_mul, map_pow, hU, map_sub, map_one, map_mul, hs, map_add, map_one] at h1
  have h2 := congrArg c he
  rw [map_mul, map_pow, map_sub, map_one, map_mul, hc, map_add, map_one] at h2
  have hn : U^3 * c U ^ 3 = 1 := by rw [← mul_pow, hN, one_pow]
  have hz : i ≠ 0 := by
    intro h
    rw [h] at hi
    norm_num at hi
  have ht : t * s t = 1 := by
    apply mul_left_cancel₀ (show 2*i ≠ 0 from mul_ne_zero (by norm_num) hz)
    linear_combination (1-s t)*he - (1-t) * h1
  have hct : c t = -t := by
    have a : (1-t)*(1-c t) = (1+t)*(1+c t) := by
      calc
        _ = U^3 * (1-t) * (c U^3 * (1-c t)) := by
          linear_combination -(1-t)*(1-c t)*hn
        _ = _ := by rw [he, h2]; linear_combination -(1+t)*(1+c t)*hi
    apply mul_left_cancel₀ (show (2:K) ≠ 0 by norm_num)
    linear_combination -a
  rw [map_pow] at hb
  have h8 : (t^4)^2 = 1 := by rw [sq, ← (show t^4 * s t ^ 4 = t^4 * t^4 by rw [hb]), ← mul_pow, ht, one_pow]
  rcases sq_eq_one_iff.mp h8 with H | H
  · exact H
  have hh : (t^2)^2 = i^2 := by rw [← pow_mul, hi]; exact H
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with ht' | ht' <;>
    have hy := congrArg c ht' <;> rw [map_pow, hct, neg_sq, ht'] at hy <;>
    simp only [map_neg, hc] at hy <;>
    exfalso <;> apply hz <;> apply mul_left_cancel₀ (show (2:K) ≠ 0 by norm_num) <;>
    first | linear_combination hy | linear_combination -hy

end

#print axioms identity
#print axioms strict
#print axioms infinityBound
#print axioms infinityRatio
#print axioms fourthPower

end SpectralInputs
