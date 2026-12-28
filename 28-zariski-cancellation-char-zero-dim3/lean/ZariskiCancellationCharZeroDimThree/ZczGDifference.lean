import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {R : Type*} [CommRing R]

/-- The divided difference of the cubic, including along the diagonal. -/
def guptaDelta (r s : R) := r ^ 2 + r * s + s ^ 2

theorem gupta_cube (v d p : R) :
    (v + d * p) ^ 3 = v ^ 3 + d * (p * guptaDelta (v + d * p) v) := by
  unfold guptaDelta
  ring

/-- A divided difference identity with no division by the scale factor. -/
theorem gupta_difference (v d b p : R) :
    (b - p) * guptaDelta (v + d * p) (v + d * b) =
      b * guptaDelta (v + d * b) v - p * guptaDelta (v + d * p) v := by
  unfold guptaDelta
  ring

variable [CharP R 2]

theorem gupta_add_difference (v d b p : R) :
    (b + p) * guptaDelta (v + d * p) (v + d * b) =
      b * guptaDelta (v + d * b) v + p * guptaDelta (v + d * p) v := by
  simpa only [CharTwo.sub_eq_add] using gupta_difference v d b p

theorem gupta_delta_square (r s : R) :
    guptaDelta r s ^ 2 = guptaDelta (r ^ 2) (s ^ 2) := by
  simp only [guptaDelta, CharTwo.add_sq, mul_pow]

/-- Frobenius transforms the scaled increment from the square to the fourth power. -/
theorem gupta_square (u d c : R) :
    (u ^ 2 + d * c) ^ 2 = u ^ 4 + d * (d * c ^ 2) := by
  rw [CharTwo.add_sq]
  ring

end ZariskiCancellationCharZeroDimThree
