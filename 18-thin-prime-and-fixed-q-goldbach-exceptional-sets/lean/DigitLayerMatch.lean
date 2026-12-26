import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DigitLayerMatch

/-- Three complementary pairs of cuts determine the four-factor upper charge. -/
theorem complementary_credit {a b c d e f : ℝ}
    (ha : a + b = 1) (hc : c + d = 1) (he : e + f = 1) :
    1 - 4 + (1+a) + (1+b) + (1+c) + (1+d) + (1+e) + (1+f) = 6 := by
  linarith

/-- A half credit on the three-factor slice has exactly the stated deficit. -/
theorem three_charge (w q : ℝ) :
    1 - 2 - w + (1 + w - q*(1/2+w)) = -q*(1/2+w) := by
  ring

/-- The pair credit vanishes from the lower four-factor correction. -/
theorem four_charge : (1:ℝ) - 4 + 6*(1/2) = 0 := by
  norm_num

/-- If at most one slot meets the transition of the short sieve, the
single and pair corrections reconstruct the exact product. -/
theorem transition (f a b c d : ℝ) :
    1 - (1-f*(1-a)) - b - c - d +
        (1-f)*b + (1-f)*c + (1-f)*d =
      f*(1-a-b-c-d) := by
  ring

/-- There cannot be two such slots in an uncovered quadruple. -/
theorem one_transition {a b c d z x : ℝ} (hs : a+b+c+d = 1)
    (hc : c ≤ x) (hd : d ≤ x) (hz : 2*z+2*x < 1) :
    z < a ∨ z < b := by
  by_cases h : z < a
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-- A large fourth slot leaves a pair in the usable interval. -/
theorem large_fourth {a b c d e x : ℝ} (hs : a+b+c+d = 1)
    (hd : e ≤ d) (he : 2 < 5*e)
    (hab : x < a+b) (hac : x < a+c) (hbc : x < b+c) :
    (x < a+b ∧ a+b < e) ∨ (x < a+c ∧ a+c < e) ∨
    (x < b+c ∧ b+c < e) := by
  by_cases h : a+b < e
  · exact Or.inl ⟨hab,h⟩
  by_cases h' : a+c < e
  · exact Or.inr (Or.inl ⟨hac,h'⟩)
  · exact Or.inr (Or.inr ⟨hbc,by linarith⟩)

/-- Five slots have an admissible pair if every pair exceeds the lower limit. -/
theorem five_minimum {a b c d e cut : ℝ} (hs : a+b+c+d+e = 1)
    (hb : b ≤ c) (hc : b ≤ d) (hd : b ≤ e)
    (ha : a ≤ b) (he : 2 < 5*cut) : a+b < cut := by
  linarith

/-- Convex mixing of the third and fourth moment data. -/
theorem weighted_remainder {k t h₃ h₄ u v : ℝ}
    (hk : 0 ≤ k) (ht : 0 ≤ t) (ha : h₃ ≤ u) (hb : h₄ ≤ v) :
    k^2 + 2*k*t*h₃/3 + t^2*h₄/6 ≤ k^2 + 2*k*t*u/3 + t^2*v/6 := by
  linarith [mul_le_mul_of_nonneg_left ha (mul_nonneg hk ht),
    mul_le_mul_of_nonneg_left hb (sq_nonneg t)]

end DigitLayerMatch
#print axioms DigitLayerMatch.complementary_credit
#print axioms DigitLayerMatch.three_charge
#print axioms DigitLayerMatch.four_charge
#print axioms DigitLayerMatch.transition
#print axioms DigitLayerMatch.one_transition
#print axioms DigitLayerMatch.large_fourth
#print axioms DigitLayerMatch.five_minimum
#print axioms DigitLayerMatch.weighted_remainder
