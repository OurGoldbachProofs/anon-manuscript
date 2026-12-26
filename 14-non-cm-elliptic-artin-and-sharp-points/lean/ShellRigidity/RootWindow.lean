import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

namespace RootWindow
open Finset

-- Length units are 100 times pi times the squared norm, u is twice the dot product.
def Link (a d u i : ℝ) : Prop :=
  (i = 0 ∧ -(a+d-878) ≤ u ∧ u ≤ a+d-878) ∨
  (i = 1 ∧ a+d-562 ≤ u ∧ u ≤ a+d-494) ∨
  (i = -1 ∧ -(a+d-494) ≤ u ∧ u ≤ -(a+d-562))

-- For the three signed sides of a triangle the incidence sums to zero.
theorem incidence (a b c d u v w i j k : ℝ)
    (ha : 494 ≤ a) (hA : a ≤ 562) (hb : 494 ≤ b) (hB : b ≤ 562)
    (hc : 494 ≤ c) (hC : c ≤ 562) (hd : 494 ≤ d) (hD : d ≤ 562)
    (h : u+v+w=0) (hu : Link a d u i) (hv : Link b d v j)
    (hw : Link c d w k) : i+j+k = 0 := by
  rcases hu with ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ <;>
    rcases hv with ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ <;>
    rcases hw with ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ <;> first | norm_num1; done | linarith

theorem angular (x y z : ℝ) (hx : 43/100 ≤ x) (hy : 43/100 ≤ y)
    (hz : 43/100 ≤ z) (h : x^2+y^2+z^2+2*x*y*z=1) :
    x^2+y^2+z^2 ≤ 841/1000 := by
  have hxy := mul_le_mul hx hy (by norm_num) (by linarith)
  have hxyz := mul_le_mul hxy hz (by norm_num) (by linarith)
  linarith

-- The total squared inner products of any competing type violate the trace bound.
theorem traceCut (c g : ℝ) (hc : c ≤ 504)
    (hg : g ≤ 36 + c*(841/3000) + (36*35-c)*(22/100)^2)
    (hw : 36^2 ≤ 6*g) : False := by
  linarith

theorem indexCut (j t : ℝ) (hj : 2 ≤ j) (ht : t ≤ 562/523)
    (ht0 : 0 ≤ t) (h : j^2 ≤ t^6) : False := by
  have hp := pow_le_pow_left₀ ht0 ht 6
  nlinarith

theorem variance (u r : ℝ) (hu : 523 ≤ u)
    (h : u^2*r/24 ≤ (562-u)*(u-494)) (hr : 0 ≤ r) : r ≤ 21/200 := by
  have hs : (523:ℝ)^2 ≤ u^2 := by nlinarith
  linarith only [h, sq_nonneg (u-528), mul_le_mul_of_nonneg_right hs hr]

end RootWindow

#print axioms RootWindow.incidence
#print axioms RootWindow.angular
#print axioms RootWindow.traceCut
#print axioms RootWindow.indexCut
#print axioms RootWindow.variance
