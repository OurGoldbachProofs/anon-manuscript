import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {I F : Type} [Fintype I] [DecidableEq I] [Field F]

theorem nonsingular_action (A : Matrix I I F) (h : A.det ≠ 0) :
    Function.Bijective A.mulVec := by
  have hi : IsUnit A.det := isUnit_iff_ne_zero.mpr h
  constructor
  · intro v w he
    have he' := congrArg (A⁻¹).mulVec he
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hi, Matrix.one_mulVec] using he'
  · intro b
    refine ⟨(A⁻¹).mulVec b, ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hi, Matrix.one_mulVec]

theorem eliminate_error (A : Matrix I I F) (h : A.det ≠ 0) (b : I → F) :
    ∃! x, b + A.mulVec x = 0 := by
  obtain ⟨x,hx⟩ := (nonsingular_action A h).2 (-b)
  refine ⟨x,by dsimp; rw [hx,add_neg_cancel],fun y hy => (nonsingular_action A h).1 ?_⟩
  rw [hx]
  exact eq_neg_of_add_eq_zero_right hy

end LabuteMildnessAndTameGaloisSystems

end
