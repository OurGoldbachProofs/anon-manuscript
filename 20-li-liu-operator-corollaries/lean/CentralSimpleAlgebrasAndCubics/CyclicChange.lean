import CentralSimpleAlgebrasAndCubics.CyclicPresentation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace CentralSimpleAlgebrasAndCubics
namespace Cyclic

variable {F : Type*} [Field F]

open scoped TensorProduct

variable (E : Type*) [Field E] [Algebra F E]
variable (a b ω : F)

abbrev Extended :=
  Symbol (algebraMap F E a) (algebraMap F E b) (algebraMap F E ω)

def extend : Symbol a b ω →ₐ[F] Extended E a b ω :=
  realize (u := X (algebraMap F E a) (algebraMap F E b) (algebraMap F E ω))
    (v := Y (algebraMap F E a) (algebraMap F E b) (algebraMap F E ω))
    (by rw [cubeX, ← IsScalarTower.algebraMap_apply F E])
    (by rw [cubeY, ← IsScalarTower.algebraMap_apply F E])
    (by rw [braid, IsScalarTower.algebraMap_smul])

theorem extend_X :
    extend E a b ω (X a b ω) = X (algebraMap F E a) (algebraMap F E b) (algebraMap F E ω) :=
  realize_X _ _ _

theorem extend_Y :
    extend E a b ω (Y a b ω) = Y (algebraMap F E a) (algebraMap F E b) (algebraMap F E ω) :=
  realize_Y _ _ _

def descent : Extended E a b ω →ₐ[E] E ⊗[F] Symbol a b ω :=
  realize (u := Algebra.TensorProduct.includeRight (R := F) (A := E) (X a b ω))
    (v := Algebra.TensorProduct.includeRight (R := F) (A := E) (Y a b ω))
    (by rw [← map_pow, cubeX, AlgHom.commutes, ← IsScalarTower.algebraMap_apply F E])
    (by rw [← map_pow, cubeY, AlgHom.commutes, ← IsScalarTower.algebraMap_apply F E])
    (by rw [← map_mul, braid, map_smul, map_mul, IsScalarTower.algebraMap_smul])

theorem descent_X :
    descent E a b ω (X (algebraMap F E a) (algebraMap F E b) (algebraMap F E ω)) =
      Algebra.TensorProduct.includeRight (R := F) (A := E) (X a b ω) :=
  realize_X _ _ _

theorem descent_Y :
    descent E a b ω (Y (algebraMap F E a) (algebraMap F E b) (algebraMap F E ω)) =
      Algebra.TensorProduct.includeRight (R := F) (A := E) (Y a b ω) :=
  realize_Y _ _ _

theorem scalar_commutes (x : E) (y : Symbol a b ω) :
    Commute (Algebra.ofId E _ x) (extend E a b ω y) := Algebra.commutes _ _

def scalarLift : E ⊗[F] Symbol a b ω →ₐ[E] Extended E a b ω :=
  Algebra.TensorProduct.lift (Algebra.ofId E _) (extend E a b ω) (scalar_commutes E a b ω)

theorem scalarLift_right (z : Symbol a b ω) :
    scalarLift E a b ω (Algebra.TensorProduct.includeRight (R := F) (A := E) z) =
      extend E a b ω z := by
  rw [scalarLift, Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.lift_tmul,
    map_one, one_mul]

theorem left_inverse :
    (descent E a b ω).comp (scalarLift E a b ω) = AlgHom.id E (E ⊗[F] Symbol a b ω) := by
  apply Algebra.TensorProduct.ext
  · ext
  · apply hom_ext
    · simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, scalarLift_right, extend_X,
        descent_X, AlgHom.id_apply]
    · simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, scalarLift_right, extend_Y,
        descent_Y, AlgHom.id_apply]

theorem right_inverse :
    (scalarLift E a b ω).comp (descent E a b ω) = AlgHom.id E (Extended E a b ω) := by
  apply hom_ext
  · simp only [AlgHom.comp_apply, descent_X, scalarLift_right, extend_X, AlgHom.id_apply]
  · simp only [AlgHom.comp_apply, descent_Y, scalarLift_right, extend_Y, AlgHom.id_apply]

/-- Scalar extension preserves the presentation even before imposing nondegeneracy. -/
def baseChange : E ⊗[F] Symbol a b ω ≃ₐ[E] Extended E a b ω :=
  AlgEquiv.ofAlgHom (scalarLift E a b ω) (descent E a b ω)
    (right_inverse E a b ω) (left_inverse E a b ω)

theorem baseChange_tmul (e : E) (z : Symbol a b ω) :
    baseChange E a b ω (e ⊗ₜ[F] z) = e • extend E a b ω z := by
  rw [baseChange, AlgEquiv.ofAlgHom_apply, scalarLift, Algebra.TensorProduct.lift_tmul,
    Algebra.smul_def, Algebra.ofId_apply]

end Cyclic
end CentralSimpleAlgebrasAndCubics
end
