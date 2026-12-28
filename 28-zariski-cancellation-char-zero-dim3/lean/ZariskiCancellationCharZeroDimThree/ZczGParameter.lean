import ZariskiCancellationCharZeroDimThree.ZczGDifference

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {R : Type*} [CommRing R]

/-- Auxiliary quantity q, whose square differs from t by the line equation. -/
def guptaQ (z t : R) := z ^ 2 + t ^ 3

/-- Parameter on the plane line. -/
def guptaH (z t : R) := z + guptaQ z t ^ 3

/-- First coordinate of the plane parametrization. -/
def guptaP (u : R) := u + (u ^ 2) ^ 3

variable [CharP R 2]

theorem gupta_split (z t : R) : z ^ 4 + t + t ^ 6 = guptaQ z t ^ 2 + t := by
  rw [guptaQ, CharTwo.add_sq]
  ring

theorem gupta_q_line (u : R) : guptaQ (guptaP u) (u ^ 4) = u ^ 2 := by
  rw [guptaQ, guptaP, CharTwo.add_sq, show ((u ^ 2) ^ 3) ^ 2 = (u ^ 4) ^ 3 by ring,
      CharTwo.add_cancel_right]

theorem gupta_h_line (u : R) : guptaH (guptaP u) (u ^ 4) = u := by
  rw [guptaH, gupta_q_line, guptaP, CharTwo.add_cancel_right]

theorem gupta_line_zero (u : R) : guptaP u ^ 4 + u ^ 4 + (u ^ 4) ^ 6 = 0 := by
  rw [gupta_split, gupta_q_line, show (u ^ 2) ^ 2 = u ^ 4 by ring, CharTwo.add_self_eq_zero]

/-- On an arbitrary thickening of the line, no root extraction is needed. -/
theorem gupta_q_correction (z t : R) :
    guptaQ z t = guptaH z t ^ 2 +
      (guptaQ z t ^ 2 + t) * guptaDelta (guptaQ z t ^ 2) t := by
  have he : (guptaQ z t ^ 2 + t) * guptaDelta (guptaQ z t ^ 2) t =
      (guptaQ z t ^ 3) ^ 2 + t ^ 3 := by
    rw [← CharTwo.sub_eq_add, ← CharTwo.sub_eq_add]
    unfold guptaDelta
    ring
  rw [he, guptaH, CharTwo.add_sq, ← add_assoc, CharTwo.add_cancel_right]
  rfl

end ZariskiCancellationCharZeroDimThree
