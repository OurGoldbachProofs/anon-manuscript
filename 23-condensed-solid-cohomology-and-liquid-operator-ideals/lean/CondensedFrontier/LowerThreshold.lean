import CondensedDeep.LowerConflict

/-! Eliminate cube roots from the two strict price tests. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section

namespace CondensedFrontier.Lower
open CondensedAnalytic.LiquidTheory.Price
open CondensedAnalytic.OperatorIdeals.C1
open CondensedDeep

def below (x y z : ℝ) : Prop := (z-x-y)^3 < 27*x*y*z

lemma below_iff {x y z : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    below x y z ↔ z < (root x + root y)^3 := by
  have ha := root_pos hx
  have hb := root_nn hy
  have hc := root_nn hz
  have ht : 0 < (root z + root x)^2 + (root z + root y)^2 + (root x - root y)^2 :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
      (sq_pos_of_pos (add_pos_of_nonneg_of_pos hc ha)) (sq_nonneg _)) (sq_nonneg _)
  have he : ((root z + root x)^2 + (root z + root y)^2 + (root x - root y)^2) *
      (root z - (root x + root y)) = 2 * ((z-x-y) - 3*root x*root y*root z) := by
    linear_combination 2 * root_cube hz - 2 * root_cube hx.le - 2 * root_cube hy
  have hp : (3*root x*root y*root z)^3 = 27*x*y*z := by
    rw [mul_pow, mul_pow, mul_pow, root_cube hx.le, root_cube hy, root_cube hz]
    norm_num
  have hh : below x y z ↔ z-x-y < 3*root x*root y*root z := by
    rw [below, ← hp]
    exact (Odd.strictMono_pow (by decide : Odd 3)).lt_iff_lt
  rw [hh, ← root_cube hz, (Odd.strictMono_pow (by decide : Odd 3)).lt_iff_lt, root_cube hz]
  change _ ↔ root z < root x + root y
  rw [← sub_neg, ← mul_lt_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2), mul_zero,
    ← he, ← mul_zero ((root z + root x)^2 + (root z + root y)^2 + (root x - root y)^2),
    mul_lt_mul_iff_right₀ ht, sub_neg]

theorem two_tests {a b c : ℝ} (hb : 0 < b) (hab : b ≤ a) (hc : 0 < c)
    (hr : below (a^2*(a^2+b^2)) (b^2*(a^2+b^2)) (c*((a+b)^2)^2))
    (hp : below ((a^2+b^2)^2) (2*(b^2)^2) (c*((a+b)^2)^2)) :
    Exceeds c := by
  have ha := hb.trans_le hab
  apply conflict_criterion hb hab hc
  unfold CondensedAnalytic.OperatorIdeals.C1.price
  rcases min_choice (root (a^2*(a^2+b^2)) + root (b^2*(a^2+b^2)))
    (root ((a^2+b^2)^2) + root (2*(b^2)^2)) with h | h
  · rw [h]
    exact (below_iff (by positivity) (by positivity) (by positivity)).mp hr
  · rw [h]
    exact (below_iff (by positivity) (by positivity) (by positivity)).mp hp

theorem threshold :
    Exceeds (10307198153111859813608924827209156528470 / 10^40) := by
  apply two_tests (a := 88981734043100041446) (b := 57169028311637397923)
  all_goals norm_num [below]

end CondensedFrontier.Lower
