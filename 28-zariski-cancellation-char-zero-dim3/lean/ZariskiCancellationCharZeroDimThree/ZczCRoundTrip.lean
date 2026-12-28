import ZariskiCancellationCharZeroDimThree.ZczCCoordinates

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Stable

variable {R : Type} [CommRing R]

def forward (p c : R) (a : Row R) : Row R × R :=
  let t := build p c a
  (move p c t.2 t.1, t.2)

def backward (p c : R) (v : Row R) (w : R) : Row R :=
  read p c (move p c (-w) v) w

theorem forward_eq (p c : R) (a : Row R) : H p c (forward p c a).1 = 0 := by
  simp only [forward, motion_H, build_eq]

theorem free_roundtrip (p c : R) (a : Row R) :
    backward p c (forward p c a).1 (forward p c a).2 = a := by
  simp only [backward, forward, motion_neg, read_build]

theorem cyl_roundtrip (p c : R) (v : Row R) (w : R) (h : H p c v = 0) :
    forward p c (backward p c v w) = (v,w) := by
  have ht : H p c (move p c (-w) v) + p^3*w = 0 := by rw [motion_H, h]; ring
  have hm := motion_neg p c (-w) v
  rw [neg_neg] at hm
  simp only [forward, backward, build_read _ _ _ _ ht, hm]

end ZariskiCancellationCharZeroDimThree.Stable
