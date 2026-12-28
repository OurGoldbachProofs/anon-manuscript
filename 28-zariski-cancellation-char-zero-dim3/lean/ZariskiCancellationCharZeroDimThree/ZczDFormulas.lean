import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree.Danielewski

variable {R : Type} [CommRing R]

/-- Coordinates on the first surface from a point on the second cylinder. -/
def firstY (x y z t : R) := x*y + 2*z*t + x*t^2
def firstZ (x z t : R) := z + x*t
def firstT (c x y z t : R) := -c * (z*y + 3*x*y*t + 3*z*t^2 + x*t^3)

/-- Coordinates on the second surface from a point on the first cylinder. -/
def secondT (c x y z t : R) := x*t + c*z*y
def secondZ (c x y z t : R) := z - x*secondT c x y z t
def secondY (c x y z t : R) := -y^2 - 2*z*t + secondT c x y z t ^ 2

theorem first_relation {x y z : R} (h : x^2 * y = z^2 - 1) (t : R) :
    x * firstY x y z t = firstZ x z t ^ 2 - 1 := by
  unfold firstY firstZ
  linear_combination h

theorem second_relation {c : R} (hc : 2*c = 1)
    {x y z : R} (h : x * y = z^2 - 1) (t : R) :
    x^2 * secondY c x y z t = secondZ c x y z t ^ 2 - 1 := by
  unfold secondY secondZ secondT
  linear_combination (1-x*y)*h + x*y*z^2*hc

theorem second_first_T {c : R} (hc : 2*c = 1)
    {x y z : R} (h : x^2 * y = z^2 - 1) (t : R) :
    secondT c x (firstY x y z t) (firstZ x z t) (firstT c x y z t) = t := by
  unfold secondT firstY firstZ firstT
  linear_combination -2*c*t*h + t*hc

theorem second_first_Z {c : R} (hc : 2*c = 1)
    {x y z : R} (h : x^2 * y = z^2 - 1) (t : R) :
    secondZ c x (firstY x y z t) (firstZ x z t) (firstT c x y z t) = z := by
  rw [secondZ, second_first_T hc h, firstZ, add_sub_cancel_right]

theorem second_first_Y {c : R} (hc : 2*c = 1)
    {x y z : R} (h : x^2 * y = z^2 - 1) (t : R) :
    secondY c x (firstY x y z t) (firstZ x z t) (firstT c x y z t) = y := by
  rw [secondY, second_first_T hc h]
  unfold firstY firstZ firstT
  linear_combination (t^2-y)*h + (z+x*t)*(z*y + 3*x*y*t + 3*z*t^2 + x*t^3)*hc

theorem first_second_Z (c x y z t : R) :
    firstZ x (secondZ c x y z t) (secondT c x y z t) = z := by
  rw [firstZ, secondZ, sub_add_cancel]

theorem first_second_Y {c : R} (hc : 2*c = 1)
    {x y z : R} (h : x * y = z^2 - 1) (t : R) :
    firstY x (secondY c x y z t) (secondZ c x y z t) (secondT c x y z t) = y := by
  unfold firstY secondY secondZ secondT
  linear_combination -y*h + z^2*y*hc

theorem first_second_T {c : R} (hc : 2*c = 1)
    {x y z : R} (h : x * y = z^2 - 1) (t : R) :
    firstT c x (secondY c x y z t) (secondZ c x y z t) (secondT c x y z t) = t := by
  let w := secondT c x y z t
  have hw : 2*w = 2*x*t+z*y := by
    unfold w secondT
    linear_combination z*y*hc
  have ha :
      secondZ c x y z t * secondY c x y z t + 3*x*secondY c x y z t*w +
        3*secondZ c x y z t*w^2 + x*w^3 = -2*t := by
    change (z-x*w)*(-y^2-2*z*t+w^2) + 3*x*(-y^2-2*z*t+w^2)*w +
      3*(z-x*w)*w^2 + x*w^3 = -2*t
    linear_combination (2*t-2*y*w)*h + (2*z*w+y)*hw
  rw [firstT, ha]
  linear_combination t*hc

end ZariskiCancellationCharZeroDimThree.Danielewski
