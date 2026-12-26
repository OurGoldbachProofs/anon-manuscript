import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OrdinaryMinorant

theorem erase (c h : ℝ) (hc : 0 ≤ c) (hh : 1 ≤ h) :
    c * (1-h) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc (by linarith)

theorem balanced_debit (c h y : ℝ) (hc : 0 ≤ c) (hu : c ≤ 1)
    (hh : 0 ≤ h) (hy : 1 ≤ y) : c * (1-h) - y ≤ 0 := by
  nlinarith [mul_nonneg hc hh]

theorem crossing (s u : ℝ) (hs : s < 255/1000) (hu : u ≤ 1174/10000)
    (he : 255/1000 ≤ s+u) : 255/1000 ≤ s+u ∧ s+u < 3725/10000 :=
  ⟨he, by linarith⟩

theorem complement (s p : ℝ) (hs : s < 255/1000) (hp : p ≤ 49/100) :
    255/1000 < 1-p-s := by linarith

theorem repeated (t : ℝ) (ht : 117/1000 ≤ t) (ht' : t ≤ 13/100) :
    t + 3/4*(1-2*t) ≤ 692/1000 ∧ 2*(2*t+1/5) < 1 := by
  constructor <;> linarith

theorem repeated_budget (x u : ℝ) (hu : 234/1000 ≤ u)
    (hs : x+u < 255/1000) : 692/1000 < (3-x)/4 := by linarith

theorem rank_exclusion (r s : ℝ) (hr : 255/1000 ≤ r) (hr' : r ≤ 3725/10000)
    (h : min r (min (1-2*r) (1/3)) ≤ s) : 255/1000 ≤ s := by
  exact le_trans (le_min hr (le_min (by linarith) (by norm_num))) h

theorem moment (x u : ℝ) (h : 255/1000 ≤ x+u) :
    ((5-(x+u))/2-1)/2 ≤ 549/800 := by linarith

theorem flat_model (p d : ℝ) (hp : p ≤ 5001/10000) (hd : d ≤ 151/1000) :
    p+d < 66/100 := by linarith

theorem mass (c w : ℝ) (hc : 355/1000 ≤ c) (hw : w ≤ 281/1000) :
    74/1000 ≤ c-w := by linarith

end OrdinaryMinorant
#print axioms OrdinaryMinorant.erase
#print axioms OrdinaryMinorant.balanced_debit
#print axioms OrdinaryMinorant.crossing
#print axioms OrdinaryMinorant.complement
#print axioms OrdinaryMinorant.repeated
#print axioms OrdinaryMinorant.repeated_budget
#print axioms OrdinaryMinorant.rank_exclusion
#print axioms OrdinaryMinorant.moment
#print axioms OrdinaryMinorant.flat_model
#print axioms OrdinaryMinorant.mass
