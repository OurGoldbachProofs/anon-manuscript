import BostonMarkinMinimalRamificationLifting.BmrCorrection

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

variable {G : Type} [Group G]

theorem old_row_stable {H : Type} [Group H] (π : G →* H) (x y t a : G)
    (hk : a ∈ π.ker) (hh : π y * π x * (π y)⁻¹ = π t) :
    π (a*y) * π x * (π (a*y))⁻¹ = π t := by
  rw [map_mul,MonoidHom.mem_ker.mp hk,one_mul,hh]

theorem old_row_stable_iff {H : Type} [Group H] (π : G →* H) (x y t a : G)
    (hh : π y * π x * (π y)⁻¹ = π t) :
    π (a*y) * π x * (π (a*y))⁻¹ = π t ↔ Commute (π a) (π t) := by
  have he : π (a*y) * π x * (π (a*y))⁻¹ =
      π a * (π y * π x * (π y)⁻¹) * (π a)⁻¹ := by
    rw [map_mul]
    group
  rw [he,hh,mul_inv_eq_iff_eq_mul]
  rfl

end BostonMarkinMinimalRamificationLifting

end
