import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

noncomputable def correction (M : Matrix J J K) (b : J → K) :=
  M.det⁻¹ • M.cramer (-b)

theorem correction_zero (M : Matrix J J K) (h : M.det ≠ 0) (b : J → K) :
    M.mulVec (correction M b) + b = 0 := by
  rw [correction, Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul,
    inv_mul_cancel₀ h, one_smul, neg_add_cancel]

theorem affine_bijective (M : Matrix J J K) (h : M.det ≠ 0) (b : J → K) :
    Function.Bijective (fun x => M.mulVec x + b) := by
  have hu := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr h)
  constructor
  · exact fun _ _ e => Matrix.mulVec_injective_of_isUnit hu (add_right_cancel e)
  · intro y
    obtain ⟨x,hx⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu (y - b)
    exact ⟨x, (sub_eq_iff_eq_add.mp hx.symm).symm⟩

end SolvableDescentAndGrunwaldSystems
