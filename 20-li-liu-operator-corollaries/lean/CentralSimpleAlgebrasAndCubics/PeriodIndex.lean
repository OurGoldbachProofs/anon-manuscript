import CentralSimpleAlgebrasAndCubics.Conic
import CentralSimpleAlgebrasAndCubics.AlbertWall
import CentralSimpleAlgebrasAndCubics.CentralBrauer
import CentralSimpleAlgebrasAndCubics.WindowABHN

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CentralSimpleAlgebrasAndCubics

open TensorProduct Central Window
namespace Albert

noncomputable section
variable {F : Type} [Field F]

theorem stabilized {A B : CSA.{0,0} F} {n : ℕ} [NeZero n]
    (e : A ≃ₐ[F] Matrix (Fin n) (Fin n) B) : br A = br B := by
  apply Quotient.sound
  exact (show IsBrauerEquivalent A B from
    ⟨1,n,one_ne_zero,NeZero.ne _,⟨(matrixOne F A).trans e⟩⟩)

theorem double_step (A B : CSA.{0,0} F) {n : ℕ} [NeZero n]
    (e : (A ⊗[F] A) ≃ₐ[F] Matrix (Fin n) (Fin n) F) :
    br (tensor (tensor B A) A) = br B :=
  stabilized ((Algebra.TensorProduct.assoc F F F B A A).trans <|
    (Algebra.TensorProduct.congr (AlgEquiv.refl (R := F) (A₁ := B)) e).trans <|
    (matrixEquivTensor (Fin n) F B).symm)

theorem period_two (A : CSA.{0,0} F) {n : ℕ} [NeZero n]
    (e : (A ⊗[F] A) ≃ₐ[F] Matrix (Fin n) (Fin n) F)
    (h : br A ≠ br (ground F)) : HasPeriod A 2 := by
  refine ⟨by decide,fun r => ?_⟩
  induction r using Nat.twoStepInduction with
  | zero => simp [twists]
  | one =>
    have he : br (twists (ground F) A 1) = br A :=
      stabilized ((Algebra.TensorProduct.lid F A).trans (matrixOne F A).symm)
    rw [he]
    exact iff_of_false h (by decide)
  | more r ih _ =>
    rw [twists,twists,double_step A _ e,
      ← Nat.dvd_add_iff_left (dvd_refl 2)]
    exact ih

theorem wall_central : Algebra.IsCentral Plane Wall := by
  have c1 := Surface.quaternion_azumaya (isUnit_iff_ne_zero.mpr (NeZero.ne (2:Plane)))
    (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr one_ne_zero)) (isUnit_iff_ne_zero.mpr x_ne)
  have c2 := Surface.quaternion_azumaya (isUnit_iff_ne_zero.mpr (NeZero.ne (2:Plane)))
    (isUnit_iff_ne_zero.mpr y_ne) (isUnit_iff_ne_zero.mpr (mul_ne_zero x_ne y_ne))
  exact tensorCentral Plane (Q (-1) x) (Q y (x*y))

def wallCSA : CSA.{0,0} Plane :=
  let _ := biquaternion_simple (neg_ne_zero.mpr one_ne_zero) x_ne y_ne (mul_ne_zero x_ne y_ne)
  let _ := wall_central
  pack Plane Wall

theorem wall_nonzero : br wallCSA ≠ br (ground Plane) := by
  have := wall_domain
  have := wall_central
  have := biquaternion_simple (neg_ne_zero.mpr one_ne_zero) x_ne y_ne (mul_ne_zero x_ne y_ne)
  intro h
  have he := divisionClassRank Plane Wall h
  rw [wall_dimension] at he
  contradiction

theorem period_index_wall :
    HasPeriod wallCSA 2 ∧ HasIndex (br wallCSA) 4 ∧
    Module.finrank Plane Wall = 16 ∧ IsDomain Wall ∧
    Nonempty ((Wall ⊗[Plane] Wall) ≃ₐ[Plane] Matrix (Fin 16) (Fin 16) Plane) := by
  let e := biquaternionSquare (neg_ne_zero.mpr one_ne_zero) x_ne y_ne (mul_ne_zero x_ne y_ne)
  exact ⟨period_two wallCSA e wall_nonzero,⟨wallCSA,rfl,wall_units,wall_dimension⟩,
    wall_dimension,wall_domain,⟨e⟩⟩

end
end Albert

end CentralSimpleAlgebrasAndCubics
