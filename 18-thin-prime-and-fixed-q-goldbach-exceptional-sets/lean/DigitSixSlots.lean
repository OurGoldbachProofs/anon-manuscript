import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DigitSixSlots

/-- On a constant density profile, every first deletion has these linear costs. -/
theorem first_cost {mass d g a r : ℝ}
    (hm : 0 < mass) (hm' : mass < 1) (ha : a = mass*g)
    (hg : a+d < g) (hr : a+d < r) (hr' : r < mass-a-d) :
    d < (1-mass)*r ∧ d < (1-mass)*(mass-r) := by
  have hlo := mul_lt_mul_of_pos_left hg hm
  have hp : 0 < 1-mass := by linarith
  constructor
  · linarith only [ha, hlo, mul_lt_mul_of_pos_left hr hp]
  · linarith only [ha, hlo, mul_lt_mul_of_pos_left hr' hp]

/-- Every nonempty subset of six equal slots has length n/6.
No choice of further subintervals can repair the first deletion. -/
theorem no_first_deletion (n : ℕ) {g a : ℝ}
    (ha : a = (47825/100000)*g) (hg : a+8696/100000 < g)
    (hl : a+8696/100000 < (n : ℝ)/6)
    (hu : (n : ℝ)/6 < 47825/100000-a-8696/100000) : False := by
  obtain ⟨h₁,h₂⟩ := first_cost (by norm_num) (by norm_num) ha hg hl hu
  rcases le_or_gt n 1 with hs | hb
  · have hh : (n : ℝ) ≤ 1 := by exact_mod_cast hs
    linarith only [h₁, hh]
  have hh : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n from hb)
  linarith only [h₂, hh]

/-- The ordinary row cannot cover either of the two smaller subset sizes. -/
theorem ordinary_excluded {r : ℝ} (hr : r ≤ 1/3) :
    r*(3*(47825/100000)-1) ≤ (8696/100000)*(1+3*(47825/100000)) := by
  linarith

/-- Rank one permits the area alternative on every short subset up to 1/3. -/
theorem rank_one_area {x u r : ℝ} (hx : x = 1-2*(47825/100000)+2*(8696/100000))
    (hu : u = 2*(8696/100000)) (hr : r ≤ 1/3) :
    r ≤ x+u ∧ 6*r-1-x ≤ 2*(x+u) := by
  constructor <;> linarith

/-- The tangent is measured in logarithms to the alphabet block size. -/
theorem tangent_obstruction {a b p h d ρ J : ℝ}
    (left : 0 < a + 2*b + 2*(749/1000000) - 2*(1252/100000))
    (right : 0 < a + 4*b + 2*(749/1000000))
    (lo : 2 ≤ p) (hi : p ≤ 4) (hh : 0 < h)
    (hd : d ≤ 1252/100000) (ht : a+p*b ≤ ρ)
    (hj : h*(749/1000000) ≤ J) :
    h*((4-p)*d-ρ)-2*J < 0 := by
  have hn : 0 < a+p*b+2*(749/1000000)-(4-p)*(1252/100000) := by
    rcases eq_or_lt_of_le lo with hl | hl
    · rw [← hl]
      linarith only [left]
    linarith only [mul_pos (sub_pos.mpr hl) right,
      mul_nonneg (sub_nonneg.mpr hi) left.le]
  have hp : (4-p)*d-ρ < 2*(749/1000000) := by
    linarith only [ht, hn, mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hi)]
  linarith only [hj, mul_lt_mul_of_pos_left hp hh]

end DigitSixSlots

#print axioms DigitSixSlots.first_cost
#print axioms DigitSixSlots.no_first_deletion
#print axioms DigitSixSlots.ordinary_excluded
#print axioms DigitSixSlots.rank_one_area
#print axioms DigitSixSlots.tangent_obstruction
