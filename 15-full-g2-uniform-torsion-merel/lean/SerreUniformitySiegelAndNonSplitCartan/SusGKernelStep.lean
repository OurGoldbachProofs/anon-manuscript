import SerreUniformitySiegelAndNonSplitCartan.SusGTraceCorrection
import SerreUniformitySiegelAndNonSplitCartan.SusGTangentSum
import SerreUniformitySiegelAndNonSplitCartan.SusGNilpotents
import SerreUniformitySiegelAndNonSplitCartan.SusGDirections

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Adelic

open scoped MatrixGroups
open Matrix Matrix.SpecialLinearGroup

local notation "Mat" => Matrix (Fin 2) (Fin 2)
variable {p r : ℕ} [NeZero r]

theorem matchKernel (hp : p.Prime) (h5 : 5 ≤ p) (hr : p ∣ r)
    (H : Subgroup SL(2, ZMod r)) (surj : ∀ y : SL(2, ZMod r),
      ∃ x ∈ H, SpecialLinearGroup.map (ZMod.castHom hr (ZMod p)) x =
        SpecialLinearGroup.map (ZMod.castHom hr (ZMod p)) y)
    {n : ℕ} (hn : 1 ≤ n) (g : SL(2, ZMod r))
    (hg : (p : Mat (ZMod r))^n ∣ g.val - 1) :
    ∃ v ∈ H, (p : Mat (ZMod r))^(n+1) ∣ g.val - v.val := by
  obtain ⟨a,b,c,h⟩ := traceCorrection p hn g hg
  obtain ⟨X,Y,Z,e,hX,hY,hZ,dX,dY,dZ⟩ := nilpotentDecomposition a b c
  obtain ⟨x,hx,ex⟩ := realizeDirection hp h5 hr H surj n hX dX
  obtain ⟨y,hy,ey⟩ := realizeDirection hp h5 hr H surj n hY dY
  obtain ⟨z,hz,ez⟩ := realizeDirection hp h5 hr H surj n hZ dZ
  have et := tangentSum hn (tangentSum hn ex ey) ez
  rw [e] at et
  refine ⟨x * y * z, H.mul_mem (H.mul_mem hx hy) hz, ?_⟩
  have ht := dvd_sub h et
  rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at ht
  exact ht

theorem differenceAfterDivision {R : Type*} [CommRing R] (u : Mat R)
    (g x : SL(2, R)) (h : u ∣ g.val - x.val) : u ∣ (g*x⁻¹).val - 1 := by
  have ht := h.mul_right (x⁻¹).val
  have hx : x.val * (x⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel x)
  rw [sub_mul, hx] at ht
  exact ht

end SerreUniformitySiegelAndNonSplitCartan.Adelic
