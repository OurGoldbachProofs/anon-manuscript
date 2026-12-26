import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace StationarySlices

noncomputable def radius (a v : ℝ) : ℝ := 2*a-1-v

theorem shortRange (a v : ℝ) (ha : a ≤ 17/25) (hi : 133/200 ≤ a-2*v)
    (hv : 0 ≤ v) : 33/100 ≤ radius a v ∧ radius a v+3/1000 < a-2*v ∧ a < 1-v := by
  unfold radius
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem diagonal (a v : ℝ) (hv : 0 ≤ v) :
    2*(a-2*v) - (radius a v+3/1000) - (1-v) ≤ -3/1000 := by
  unfold radius
  linarith

theorem derivativeTest (a v t : ℝ) (ha : a ≤ 17/25) (hi : 133/200 ≤ a-2*v)
    (hv : 0 ≤ v) (ht : 0 ≤ t) :
    (a+t-3*(radius a v+t))/6 ≤ -52/1000 ∧
    (radius a v+t-(a+t))/6 ≤ -52/1000 := by
  unfold radius
  constructor <;> linarith

theorem offDiagonal (a v t : ℝ) (ha : a ≤ 17/25) (hv : 0 ≤ v)
    (ht : t ≤ 3/1000) :
    2*(a-2*v)-(1-v)-a+(a+t)/2-26/1000 ≤ -45/10000 := by linarith

theorem lowCorner (a v : ℝ) (hi : a-2*v ≤ 133/200) :
    3*a/4-1/2-3*v/2 ≤ -1/800 := by linarith

theorem compression (x y : ℝ) (h : y+x ≠ 0) :
    (y^2-x^2)/(y+x) = y-x := by
  rw [div_eq_iff h]
  ring

theorem phaseGap (x y w : ℝ) (h : x ≠ 0) (he : w*x^3 = y/2) :
    y/x+w*x^2 = 3*w*x^2 := by
  field_simp
  linarith

end StationarySlices

#print axioms StationarySlices.shortRange
#print axioms StationarySlices.diagonal
#print axioms StationarySlices.derivativeTest
#print axioms StationarySlices.offDiagonal
#print axioms StationarySlices.lowCorner
#print axioms StationarySlices.compression
#print axioms StationarySlices.phaseGap
