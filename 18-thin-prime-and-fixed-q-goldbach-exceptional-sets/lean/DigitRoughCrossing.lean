import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DigitRoughCrossing

/-- A first crossing by more than two ordered factors is too short
to overshoot the interval. -/
theorem two_factor_stop {left right prev last : ℝ}
    (h₁ : 3*left < 2*right) (h₂ : prev ≤ left)
    (h₃ : right ≤ prev+last) : prev < 2*last := by
  linarith

/-- The least of the two selected factors is controlled by the interval width. -/
theorem both_rough {left right p q : ℝ}
    (h₁ : p ≤ left) (h₂ : q ≤ p) (h₃ : right ≤ p+q) :
    right-left ≤ p ∧ right-left ≤ q := by
  constructor <;> linarith

/-- Occupancy on the actual support forces a large primitive multiplier. -/
theorem area_limit {r x m k d F : ℝ}
    (h₁ : 4*r-1-x ≤ m) (h₂ : m ≤ k)
    (h₃ : 0 < m → 2*d ≤ k) (h₄ : r+3*k/2-m ≤ F) :
    4*r ≤ 1+x ∨ r+d ≤ F := by
  by_cases h : 4*r ≤ 1+x
  · exact Or.inl h
  · have hk := h₃ (by linarith)
    exact Or.inr (by linarith)

/-- Keep the two crossing primes apart from the remaining merged groups. -/
theorem residual_groups {r e cap u v : ℝ}
    (h₁ : 2 < 7*e) (h₂ : e ≤ r)
    (h₃ : u*e/2+v*e ≤ 1-r)
    (h₄ : u+2*v ≤ 4 ∨ 5 ≤ u+2*v)
    (h₅ : 1-r ≤ (u+2*v)*cap)
    (h₆ : 0 ≤ cap) : 1 ≤ r+4*cap := by
  rcases h₄ with h|h
  · linarith [mul_le_mul_of_nonneg_right h h₆]
  · have he : 0 ≤ e := by linarith
    linarith [mul_le_mul_of_nonneg_right h he]

/-- Eliminate the area and line branches simultaneously with the
independent upper bound on the length outside the first pair. -/
theorem no_pair {r left e x m k F a cap : ℝ}
    (h₂ : 4*r-1-x ≤ m) (h₃ : m ≤ k)
    (h₄ : 0 < m → 2*(e-left) ≤ k)
    (h₅ : r+3*k/2-m ≤ F ∨ 2*r-a ≤ F)
    (h₆ : 1 ≤ r+4*cap) (h₇ : 1+x+16*cap < 4)
    (h₈ : F+left-e+4*cap < 1)
    (h₉ : F+a+8*cap < 2) : False := by
  rcases h₅ with h|h
  · rcases area_limit h₂ h₃ h₄ h with hp|hp <;> linarith
  · linarith

/-- A singleton rough prime can fall below the usual two-factor threshold. -/
theorem singleton_exclusion {r x F m k : ℝ}
    (h₁ : 639/2000 ≤ r) (hx : 0 ≤ x) (h₂ : x ≤ 29/1000)
    (h₃ : 4*r-1-x ≤ m) (h₄ : m ≤ k)
    (h₅ : 0 < m → 2*r ≤ k)
    (h₆ : r+3*k/2-m ≤ F ∨ 2*r-x ≤ F) :
    623/1000-x/2 < F := by
  rcases h₆ with h|h
  · have hk := h₅ (by linarith)
    linarith
  · linarith

end DigitRoughCrossing
#print axioms DigitRoughCrossing.two_factor_stop
#print axioms DigitRoughCrossing.both_rough
#print axioms DigitRoughCrossing.area_limit
#print axioms DigitRoughCrossing.residual_groups
#print axioms DigitRoughCrossing.no_pair
#print axioms DigitRoughCrossing.singleton_exclusion
