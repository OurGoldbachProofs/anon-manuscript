import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExactOddAsymptotic.UniversalBreach

def quartic {K : Type} [CommRing K] (x y a : K) : K :=
  (x^2-a^2)*(y^2-1)-2*x*y

theorem point_on_cone_section {K : Type} [CommRing K] :
    quartic (-1:K) 0 (-1) - quartic (-1) 0 (-1) +
    quartic 0 (-1) (-1) - quartic (-1) 0 (-1-(-1)+(-1)) = 0 := by
  unfold quartic
  ring

/-- The bordered Hessian divided by two has a trivial kernel over every commutative ring. -/
theorem normal_kernel {K : Type} [CommRing K]
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : K)
    (h0 : x1 - x2 + x3 - x4 + x5 - x6 + x7 - x8 + x11 = 0)
    (h1 : x0 - x1 - x5 = 0)
    (h2 : -x0 + x2 + x6 = 0)
    (h3 : x0 - x7 = 0)
    (h4 : -x0 + x4 + x8 = 0)
    (h5 : x0 - x1 = 0)
    (h6 : -x0 + x2 = 0)
    (h7 : x0 - x3 - x7 - 2 * x11 = 0)
    (h8 : -x0 + x4 = 0)
    (h9 : x10 - x11 = 0)
    (h10 : x9 - 2 * x10 + x11 = 0)
    (h11 : x0 - 2 * x7 - x9 + x10 - x11 = 0)
    : x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 ∧ x5 = 0 ∧
      x6 = 0 ∧ x7 = 0 ∧ x8 = 0 ∧ x9 = 0 ∧ x10 = 0 ∧ x11 = 0 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · linear_combination h0 + h1 + h2 + 2 * h3 + h4 + h7 - h9 - h10 - h11
  · linear_combination h0 + h1 + h2 + 2 * h3 + h4 - h5 + h7 - h9 - h10 - h11
  · linear_combination h0 + h1 + h2 + 2 * h3 + h4 + h6 + h7 - h9 - h10 - h11
  · linear_combination 2 * h0 + 2 * h1 + 2 * h2 + h3 + 2 * h4 + h7
  · linear_combination h0 + h1 + h2 + 2 * h3 + h4 + h7 + h8 - h9 - h10 - h11
  · linear_combination -h1 + h5
  · linear_combination h2 - h6
  · linear_combination h0 + h1 + h2 + h3 + h4 + h7 - h9 - h10 - h11
  · linear_combination h4 - h8
  · linear_combination -h0 - h1 - h2 - h4 - h7 + 2 * h9 + h10
  · linear_combination -h0 - h1 - h2 - h4 - h7 + h9
  · linear_combination -h0 - h1 - h2 - h4 - h7

end ExactOddAsymptotic.UniversalBreach
