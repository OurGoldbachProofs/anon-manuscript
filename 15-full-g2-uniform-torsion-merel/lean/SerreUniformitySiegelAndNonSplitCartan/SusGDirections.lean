import SerreUniformitySiegelAndNonSplitCartan.SusGLiftPowers
import SerreUniformitySiegelAndNonSplitCartan.SusGReduction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Adelic

open scoped MatrixGroups
open Matrix Matrix.SpecialLinearGroup

local notation "Mat" => Matrix (Fin 2) (Fin 2)
variable {p r : ℕ} [NeZero r]

theorem realizeDirection (hp : p.Prime) (h5 : 5 ≤ p) (hr : p ∣ r)
    (H : Subgroup SL(2, ZMod r)) (surj : ∀ y : SL(2, ZMod r),
      ∃ x ∈ H, SpecialLinearGroup.map (ZMod.castHom hr (ZMod p)) x =
        SpecialLinearGroup.map (ZMod.castHom hr (ZMod p)) y)
    (n : ℕ) {Y : Mat (ZMod r)} (hy : Y^2 = 0) (hd : (Y + 1).det = 1) :
    ∃ a ∈ H, (p : Mat (ZMod r))^(n+1) ∣ a.val - 1 - (p : Mat (ZMod r))^n * Y := by
  obtain ⟨x, hx, eq⟩ := surj ⟨Y + 1, hd⟩
  have h : (p : Mat (ZMod r)) ∣ x.val - (Y + 1) := liftedDifference hr eq
  rw [add_comm Y, ← sub_sub] at h
  refine ⟨x ^ (p^n), H.pow_mem hx _, ?_⟩
  exact liftPowers hp h5 hy h n

end SerreUniformitySiegelAndNonSplitCartan.Adelic
