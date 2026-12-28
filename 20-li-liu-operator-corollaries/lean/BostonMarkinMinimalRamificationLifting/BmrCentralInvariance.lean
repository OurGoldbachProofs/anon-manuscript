import BostonMarkinMinimalRamificationLifting.BmrTameEquation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

variable {G : Type} [Group G]

theorem central_unchanged (q : ℕ) (x y z : G) (h : Commute z x) :
    defect q x (y*z) = defect q x y := by
  unfold defect
  rw [mul_inv_rev, mul_assoc y z x, h.eq]
  group

theorem central_fibre {H : Type} [Group H] (π : G →* H) (hc : π.ker ≤ Subgroup.center G)
    (q : ℕ) (x y z : G) (h : π y = π z) : defect q x y = defect q x z := by
  have hmem : y⁻¹*z ∈ π.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,h,inv_mul_cancel]
  have hh : Commute (y⁻¹*z) x := (Subgroup.mem_center_iff.mp (hc hmem) x).symm
  simpa only [mul_inv_cancel_left] using (central_unchanged q x y (y⁻¹*z) hh).symm

theorem central_impossible {H : Type} [Group H] (π : G →* H) (hc : π.ker ≤ Subgroup.center G)
    (q : ℕ) (x y : G) (h : ¬tame q x y) : ¬ ∃ z, π y = π z ∧ tame q x z := by
  rintro ⟨z,hz,ht⟩
  apply h
  rw [← defect_one,central_fibre π hc q x y z hz,defect_one]
  exact ht

end BostonMarkinMinimalRamificationLifting

end
