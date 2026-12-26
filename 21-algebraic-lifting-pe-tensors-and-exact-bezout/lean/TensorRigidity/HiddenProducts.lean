import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TensorRigidity.HiddenProducts

variable {K : Type} [CommRing K]

def discriminantTerm (a b c u : K) :=
  (u^2-a-b-c)^2 - 4*(a*b+b*c+c*a)

def slope (a b c u : K) :=
  8 * u * (u^2-a-b-c) * discriminantTerm a b c u - 128*a*b*c*u

def numerator (a b c u : K) :=
  8*a*(u^2-a+b+c)*discriminantTerm a b c u + 128*a*b*c*u^2

theorem sum_relation (x y z : K) :
    discriminantTerm (x^2) (y^2) (z^2) (x+y+z) = 8*x*y*z*(x+y+z) := by
  unfold discriminantTerm
  ring

theorem factors (x y z : K) :
    slope (x^2) (y^2) (z^2) (x+y+z) =
      128*x*y*z*(x+y)*(x+z)*(y+z)*(x+y+z) := by
  unfold slope
  rw [sum_relation]
  ring

theorem recover (x y z v : K)
    (hv : v * slope (x^2) (y^2) (z^2) (x+y+z) = 1) :
    v * numerator (x^2) (y^2) (z^2) (x+y+z) = x := by
  have h : numerator (x^2) (y^2) (z^2) (x+y+z) =
      x * slope (x^2) (y^2) (z^2) (x+y+z) := by
    unfold slope numerator
    rw [sum_relation]
    ring
  rw [h, mul_left_comm, hv, mul_one]

theorem symmetric_slope (a b c u : K) :
    slope a b c u = slope b c a u := by
  unfold slope discriminantTerm
  ring

theorem formal_diagonal (a b w X Y : K) :
    (a*X+w*Y)*X + (-w*X+b*Y)*Y = a*X^2 + b*Y^2 := by ring

theorem skew_minor (a b w : K) (h : w^2 = -(a*b)) :
    a*b - w*(-w) = 0 := by linear_combination h

theorem parameter_gap : 3 * 1 + 2 < (6 : ℕ) := by decide

end TensorRigidity.HiddenProducts
