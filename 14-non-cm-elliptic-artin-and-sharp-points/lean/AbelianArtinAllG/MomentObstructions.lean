import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Cast.Order

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace AbelianArtinAllG.MomentObstructions

theorem deficit : (1 - (1:ℚ)/4) * (1+2/5) = 1 + 1/20 := by norm_num

theorem crossing_needed {z : ℚ} :
    (1-z)*(1+2/5) ≤ 1 ↔ 2/7 ≤ z := by constructor <;> intro h <;> linarith

theorem gap : (1:ℚ)/4 < 4/15 ∧ (1-(4:ℚ)/15)*(1+2/5) = 1+2/75 ∧
    (1:ℚ)/2 + 2*(4/15) > 1 := by norm_num

theorem no_single_cut (z : ℚ) :
    1 < 1/2 + 2*z ∨ 1 < (1-z)*(1+2/5) := by
  by_contra! h
  linarith [h.1,h.2]

theorem atom_lock (mass x : ℚ) :
    (mass/x^6)^2 * (mass*x^4)^3 = mass^5 ∨ x = 0 := by
  by_cases hv : x = 0
  · exact Or.inr hv
  left
  field_simp

theorem paired_equality (m x : ℚ) (hx : 0 < x) :
    (3*m/x)^2*(3*m*x^2) = 27*m^3 := by
  field_simp
  ring

theorem triple_dual (u v w : ℚ) :
    (u+v+w)^2 - 3*(u*v+v*w+w*u) =
      ((u-v)^2+(v-w)^2+(w-u)^2)/2 := by ring

theorem inv_sum {u v w : ℚ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    9 ≤ (u+v+w)*(1/u+1/v+1/w) := by
  have h : (u+v+w)*(1/u+1/v+1/w)-9 =
      (u-v)^2/(u*v)+(v-w)^2/(v*w)+(w-u)^2/(w*u) := by
    field_simp
    ring
  exact sub_nonneg.mp (h.symm ▸ (by positivity :
    0 ≤ (u-v)^2/(u*v)+(v-w)^2/(v*w)+(w-u)^2/(w*u)))

theorem triple_cost {x y z : ℚ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    27 ≤ (1/x+1/y+1/z)^2*(x*y+y*z+z*x) := by
  have u := inv_sum (mul_pos hx hy) (mul_pos hy hz) (mul_pos hz hx)
  have h : 3*(1/(x*y)+1/(y*z)+1/(z*x)) ≤ (1/x+1/y+1/z)^2 := by
    simp only [one_div, mul_inv_rev]
    nlinarith [sq_nonneg (x⁻¹-y⁻¹), sq_nonneg (y⁻¹-z⁻¹), sq_nonneg (z⁻¹-x⁻¹)]
  linarith [mul_le_mul_of_nonneg_right h (show 0 ≤ x*y+y*z+z*x by positivity)]

theorem three_layer_model :
    (3:ℚ)/12 = 1/4 ∧ 3*(12:ℚ)^2 = 432 ∧ 144*3*(22:ℚ)/7 < 1600 := by
  norm_num

theorem pointwise_ceiling (w : ℚ) (h : w < 189/1000)
    (m : ℚ) (hm : 189/1000 < m) : 0 < m-w ∧ w < m := by
  constructor <;> linarith

end AbelianArtinAllG.MomentObstructions

#print axioms AbelianArtinAllG.MomentObstructions.deficit
#print axioms AbelianArtinAllG.MomentObstructions.crossing_needed
#print axioms AbelianArtinAllG.MomentObstructions.gap
#print axioms AbelianArtinAllG.MomentObstructions.no_single_cut
#print axioms AbelianArtinAllG.MomentObstructions.atom_lock
#print axioms AbelianArtinAllG.MomentObstructions.paired_equality
#print axioms AbelianArtinAllG.MomentObstructions.triple_dual
#print axioms AbelianArtinAllG.MomentObstructions.inv_sum
#print axioms AbelianArtinAllG.MomentObstructions.triple_cost
#print axioms AbelianArtinAllG.MomentObstructions.three_layer_model
#print axioms AbelianArtinAllG.MomentObstructions.pointwise_ceiling
