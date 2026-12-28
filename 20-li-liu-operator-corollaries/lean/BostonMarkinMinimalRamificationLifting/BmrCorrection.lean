import BostonMarkinMinimalRamificationLifting.BmrTameEquation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

open scoped commutatorElement

variable {G : Type} [Group G]

def residue (x y t : G) := y*x*y⁻¹*t⁻¹

theorem residue_one (x y t : G) : residue x y t = 1 ↔ y*x*y⁻¹ = t :=
  mul_inv_eq_one

theorem correction (x y t a : G) (h : residue x y t ∈ Subgroup.center G) :
    residue x (a*y) t = residue x y t * ⁅a,t⁆ := by
  have ha := Subgroup.mem_center_iff.mp h a
  unfold residue at *
  rw [commutatorElement_def, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← ha]
  group

theorem correctable (x y t : G) (h : residue x y t ∈ Subgroup.center G) (D : Set G) :
    (∃ a ∈ D, (a*y)*x*(a*y)⁻¹ = t) ↔ ∃ a ∈ D, ⁅a,t⁆ = (residue x y t)⁻¹ := by
  simp only [← residue_one, correction x y t _ h, mul_eq_one_iff_eq_inv]
  exact exists_congr fun _ => and_congr_right fun _ => by rw [eq_comm,inv_eq_iff_eq_inv]

end BostonMarkinMinimalRamificationLifting

end
