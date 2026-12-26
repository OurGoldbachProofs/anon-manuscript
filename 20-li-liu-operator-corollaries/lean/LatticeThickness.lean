import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LatticeThickness

theorem thinLoss (g : ℝ) (h : g ≤ 1/100) :
    (2*(1/5+g)+1/5+g+1/5)+(2/5)+2*(6/5) < 23/20+2*(7/5) := by linarith

theorem volumeGain (v w p t r : ℝ) (hw : w=2*v-1/5)
    (h : 3-2*v ≤ 2+p-3*t+r) : 4/5-w+3*t-r ≤ p := by linarith

theorem countFive (p q r s u w t e : ℝ)
    (h : p+q+r+s+u=2)
    (a : p+q ≥ 4/5-w+3*t-e) (b : p+r ≥ 4/5-w+3*t-e)
    (c : p+s ≥ 4/5-w+3*t-e) (d : p+u ≥ 4/5-w+3*t-e) :
    3*(p-2/5) ≥ -4*w+12*t-4*e := by linarith

theorem fifthLoss (u w d s e p t b r : ℝ)
    (hu : u+w ≤ 1/20+b) (hw : 3*t-r ≤ w)
    (hd : -4*w+12*t-4*r ≤ 3*d)
    (hs : s ≤ u-2*t+r) (he : 2*t-r ≤ e) (hp : t-r ≤ p) :
    -4/5+6*u+10*s-8*e-11*p+5*w/2-2*d+t ≤
      16*b-173*t/2+85*r/2 := by linarith

theorem splitMinimum (a b c d t : ℝ) (h : 0 ≤ a+b+c+d) :
    t/4 ≤ max (max (a+t) b) (max c d) := by
  have ha := le_max_left (a+t) b
  have hb := le_max_right (a+t) b
  have hc := le_max_left c d
  have hd := le_max_right c d
  have hx := le_max_left (max (a+t) b) (max c d)
  have hy := le_max_right (max (a+t) b) (max c d)
  linarith

theorem splitCost (x y z r : ℝ) (h : x+3*y=0)
    (hx : r ≤ -2-x/2) (hy : r ≤ -3-y/2)
    (hz : z=11/4) : r ≤ -z := by linarith

theorem normalisation : (173:ℚ)/32 > 5 ∧ (11:ℚ)/4 > 2 := by norm_num

end LatticeThickness

#print axioms LatticeThickness.thinLoss
#print axioms LatticeThickness.volumeGain
#print axioms LatticeThickness.countFive
#print axioms LatticeThickness.fifthLoss
#print axioms LatticeThickness.splitMinimum
#print axioms LatticeThickness.splitCost
#print axioms LatticeThickness.normalisation
