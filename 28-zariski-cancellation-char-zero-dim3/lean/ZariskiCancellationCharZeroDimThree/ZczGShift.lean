import ZariskiCancellationCharZeroDimThree.ZczGParameter

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {R : Type*} [CommRing R]

/-- The correction in the affine parameter chart, where d will be x to any power. -/
def guptaC (d u a b : R) := d * a ^ 2 + b * guptaDelta (u ^ 4 + d * b) (u ^ 4)

/-- The same correction on the hypersurface cylinder. -/
def guptaD (d y z t w : R) :=
  d * w ^ 2 + y * guptaDelta (guptaQ z t ^ 2) t

variable [CharP R 2]

/-- The correction gives exactly the first-order quotient even when d is a zero divisor. -/
theorem gupta_q_forward (d u a b : R) :
    guptaQ (guptaP u + d * a) (u ^ 4 + d * b) = u ^ 2 + d * guptaC d u a b := by
  have he := gupta_q_line u
  rw [guptaQ] at he
  rw [guptaQ, CharTwo.add_sq, gupta_cube, guptaC,
    show guptaP u ^ 2 + (d * a) ^ 2 + ((u ^ 4) ^ 3 +
      d * (b * guptaDelta (u ^ 4 + d * b) (u ^ 4))) =
      guptaP u ^ 2 + (u ^ 4) ^ 3 + d * (d * a ^ 2 +
      b * guptaDelta (u ^ 4 + d * b) (u ^ 4)) by ring, he]

theorem gupta_q_backward (d y z t w : R) (he : d * y = z ^ 4 + t + t ^ 6) :
    guptaQ z t = (guptaH z t + d * w) ^ 2 + d * guptaD d y z t w := by
  rw [gupta_split] at he
  have h := gupta_q_correction z t
  rw [← he, mul_assoc] at h
  rw [CharTwo.add_sq, guptaD, mul_add, show (d * w) ^ 2 = d * (d * w ^ 2) by ring,
      ← add_assoc, CharTwo.add_cancel_right]
  exact h

end ZariskiCancellationCharZeroDimThree
