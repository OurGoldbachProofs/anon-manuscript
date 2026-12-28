import ZariskiCancellationCharZeroDimThree.ZczGParameter

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {R : Type*} [CommRing R] [CharP R 2]

/-- Recover the plane coordinates from the intrinsic parameter on the zero locus. -/
theorem gupta_line_inverse (z t : R) (h : z ^ 4 + t + t ^ 6 = 0) :
    guptaP (guptaH z t) = z ∧ guptaH z t ^ 4 = t := by
  rw [gupta_split] at h
  have hq := gupta_q_correction z t
  rw [h, zero_mul, add_zero] at hq
  constructor
  · rw [guptaP, ← hq, guptaH, CharTwo.add_cancel_right]
  · rw [show guptaH z t ^ 4 = (guptaH z t ^ 2) ^ 2 by ring, ← hq]
    exact CharTwo.add_eq_zero.mp h

/-- A polynomial parametrization of the zero locus, natural over every ring of
characteristic two, including rings with nilpotents. -/
def guptaLineEquiv : R ≃ {a : R × R // a.1 ^ 4 + a.2 + a.2 ^ 6 = 0} where
  toFun u := ⟨(guptaP u, u ^ 4), gupta_line_zero u⟩
  invFun a := guptaH a.1.1 a.1.2
  left_inv := gupta_h_line
  right_inv := fun ⟨⟨z,t⟩, h⟩ =>
    Subtype.ext (Prod.ext (gupta_line_inverse z t h).1 (gupta_line_inverse z t h).2)

end ZariskiCancellationCharZeroDimThree
