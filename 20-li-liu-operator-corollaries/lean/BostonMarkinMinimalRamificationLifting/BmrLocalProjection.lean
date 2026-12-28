import BostonMarkinMinimalRamificationLifting.BmrTameEquation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

variable {G : Type} [Group G]
variable {H : Type} [Group H] {q : ℕ} {x y : G}

theorem tame_map (π : G →* H) (h : tame q x y) : tame q (π x) (π y) := by
  simpa only [tame,map_mul,map_inv,map_pow] using congrArg π (show y*x*y⁻¹ = x^q from h)

theorem tame_abelian {A : Type} [CommGroup A] (π : G →* A) (h : tame (q+1) x y) :
    (π x)^q = 1 := by
  rw [← (tame_power _ _ _).mp (tame_map π h)]
  exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm (π y) (π x))

theorem tame_order {A : Type} [CommGroup A] (π : G →* A) (h : tame (q+1) x y) :
    orderOf (π x) ∣ q := orderOf_dvd_of_pow_eq_one (tame_abelian π h)

theorem defect_kernel (π : G →* H) :
    defect q x y ∈ π.ker ↔ tame q (π x) (π y) := by
  rw [MonoidHom.mem_ker,← defect_one,defect,defect,map_mul,map_mul,map_mul,map_inv,map_inv,map_pow]

end BostonMarkinMinimalRamificationLifting

end
