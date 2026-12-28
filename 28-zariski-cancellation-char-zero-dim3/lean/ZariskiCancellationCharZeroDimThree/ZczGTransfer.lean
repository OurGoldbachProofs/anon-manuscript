import ZariskiCancellationCharZeroDimThree.ZczGShift

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {R : Type*} [CommRing R] [CharP R 2]

/-- The overlap identity between the two divided differences. Squaring the
w-shift contributes precisely the term required by the cubic difference. -/
theorem gupta_overlap (d u a b c q t : R)
    (hq : q = u ^ 2 + d * c) (ht : t = u ^ 4 + d * b) :
    d * (a + c * guptaDelta q (u ^ 2)) ^ 2 +
      (b + d * c ^ 2) * guptaDelta (q ^ 2) t = guptaC d u a b := by
  have hs : q ^ 2 = u ^ 4 + d * (d * c ^ 2) := by rw [hq, gupta_square]
  rw [CharTwo.add_sq, mul_pow, gupta_delta_square, hs, ht, gupta_add_difference,
      show (u ^ 2) ^ 2 = u ^ 4 by ring, mul_add, ← mul_assoc d (c ^ 2)]
  rw [add_comm (b * _), ← add_assoc, CharTwo.add_cancel_right]
  rfl

/-- Thus the two formulas compute the same correction, over arbitrary test rings. -/
theorem gupta_transfer (d u a b c y z t w : R)
    (hq : guptaQ z t = u ^ 2 + d * c) (ht : t = u ^ 4 + d * b)
    (hy : y = b + d * c ^ 2) (hw : w = a + c * guptaDelta (guptaQ z t) (u ^ 2)) :
    guptaD d y z t w = guptaC d u a b := by
  rw [guptaD, hy, hw]
  exact gupta_overlap d u a b c _ _ hq ht

end ZariskiCancellationCharZeroDimThree
