import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MarkerBalance

theorem shiftWindow (r g d t : ℝ) (hr : 0 < r) (ht : 0 < t) (hg : 0 < g) :
    (g/r)*(1+(r^2/g)*d/t) = g/r+r*d/t := by field_simp

theorem pairedWindow (x y a : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ≤ a) (k : y ≤ a) : x*y ≤ a^2 := by
  rw [sq]
  exact mul_le_mul h k hy (le_trans hx h)

theorem oldBarrier (b t : ℝ) :
    2*(1/10+t+b)+2*b-(1/2-(1/10+t))/2 = 5*t/2+4*b := by ring

theorem cancelZero (a b : ℝ) :
    a/b - a/b - a/b + a/b = 0 := by ring

theorem slabLoss (b s : ℝ) :
    2*(s+b)+2*b-(1/2-s)/2 = 5*s/2+4*b-1/4 := by ring

theorem newTable :
    (5:ℚ)/2*(99996/1000000)+4*(2/1000000)-1/4 = -1/500000 ∧
    (199990:ℚ)/2000000 < 99996/1000000 ∧
    (4:ℚ)/1000000 < 10/2000000 := by norm_num

theorem thresholdLoss (b t : ℝ) (hb : 0 ≤ b) (ht : 0 < t) :
    0 < 5*t/2+4*b := by linarith

end MarkerBalance

#print axioms MarkerBalance.shiftWindow
#print axioms MarkerBalance.pairedWindow
#print axioms MarkerBalance.oldBarrier
#print axioms MarkerBalance.cancelZero
#print axioms MarkerBalance.slabLoss
#print axioms MarkerBalance.newTable
#print axioms MarkerBalance.thresholdLoss
