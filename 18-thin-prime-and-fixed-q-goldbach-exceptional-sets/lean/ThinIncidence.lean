import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ThinIncidence

theorem fibre_product (a b m l p h k : ℝ)
    (h₁ : -a + p/2 ≤ b - l) (h₂ : -a + p/2 ≤ -m - h)
    (h₃ : k ≤ p+l+h) (hb : b ≤ 0) : m+k ≤ 2*a := by linarith

theorem width (a b m p : ℝ) (h₁ : -a + p/2 ≤ b)
    (h₂ : m ≤ a-p/2) : p+m-b ≤ 2*a := by linarith

theorem reduced_width (a b m l p h q d : ℝ)
    (h₁ : -a + p/2 ≤ b-l) (h₂ : -a+p/2 ≤ -m-h)
    (hd : d-q ≤ l+h) :
    p+m-b+(d-q) ≤ 2*a := by linarith

theorem row (m a : ℝ) (hm : m ≤ a) :
    2*m + (2*a-m) + 2*a ≤ 5*a := by linarith

theorem weighted_row (r z t : ℝ) (hz : z ≤ t) :
    5*(z-r)-z ≤ 5*(t-r)-t := by linarith

theorem layer (s v : ℝ) (hs : s ≤ 5/136) (hv : v ≤ s) :
    5*(14*v-1/2)-4*v ≤ -2*s := by linarith

theorem major (s : ℝ) (h : s ≤ 5/136) :
    7/8 + 17/200 < 1-s ∧ 3/4+17/100+s < 1-s ∧
    24*s < 1 ∧ 1-2*s ≥ 63/68 := by constructor <;> [linarith; exact ⟨by linarith, by linarith, by linarith⟩]

theorem dense_fourth (r i u : ℝ) (hr : r ≤ 1/2) (hi : i ≤ r)
    (h : -2*u ≤ -r/2+(-1/4)/4+3*(2*r-1)/4) :
    i ≤ 1/2 ∧ 19/16-u-3/8 ≤ 21/32 := by constructor <;> linarith

theorem sparse_fourth (r i u : ℝ) (h : -2*u ≤ -r/2-1/32)
    (k : -2*u-i ≤ -1+r/2-1/32) : 19/16-2*u-i/2 ≤ 21/32 := by linarith

theorem small_height (r i u : ℝ) (hr : r ≤ 1/4)
    (k : -2*u-i ≤ -1+3*r/8) : 3/2-2*u-i ≤ 19/32 := by linarith

theorem cubic_budget : ∃ i u w : ℝ, 4*u+i = 1 ∧ 2*u+i ≥ 2/3 ∧
    4*w-i = 19/8 ∧ 2*w-i ≤ 1 ∧ w ≤ 3/4 ∧ 2*w-2*u-i = 11/16 := by
  exact ⟨17/40, 23/160, 7/10, by norm_num⟩

end ThinIncidence
#print axioms ThinIncidence.fibre_product
#print axioms ThinIncidence.width
#print axioms ThinIncidence.reduced_width
#print axioms ThinIncidence.row
#print axioms ThinIncidence.weighted_row
#print axioms ThinIncidence.layer
#print axioms ThinIncidence.major
#print axioms ThinIncidence.dense_fourth
#print axioms ThinIncidence.sparse_fourth
#print axioms ThinIncidence.small_height
#print axioms ThinIncidence.cubic_budget
