import KugaSatakeCliffordLifting.KscSpinFour
import KugaSatakeCliffordLifting.KscCentralVolume

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace KugaSatakeCliffordLifting

open CliffordAlgebra
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {Q : QuadraticForm K V} {R : QuadraticForm K W}
open Matrix
open scoped TensorProduct Kronecker
variable [CharZero K] (D : Orthogonal Q 5)
  (h : (frame D).q (second 3) = 1) (k : (shrink (frame D)).q (second 1) = 1)

def biquatMat : biquat D ≃ₐ[K] FourMat K :=
  (Algebra.TensorProduct.congr (blockRep _ h) (blockRep _ k)).trans
    (Matrix.kroneckerAlgEquiv _ _ K)

def weilMatrix : even Q ≃ₐ[K] FourMat (Quad (-discSix D)) :=
  (evenSix D).symm.trans ((Algebra.TensorProduct.comm K _ _).trans
    ((Algebra.TensorProduct.congr AlgEquiv.refl (biquatMat D h k)).trans
     (matrixEquivTensor _ K _).symm))

theorem weilPure (x : biquat D) (z : Quad (-discSix D)) :
    weilMatrix D h k (evenSix D (x ⊗ₜ[K] z)) =
      z • (biquatMat D h k x).map (algebraMap K (Quad (-discSix D))) := by
  rw [weilMatrix,AlgEquiv.trans_apply,AlgEquiv.symm_apply_apply]
  rfl

theorem weilCenter (z : Quad (-discSix D)) :
    weilMatrix D h k (centralAction (evenSix D) z) = z • 1 := by
  change weilMatrix D h k (evenSix D (1 ⊗ₜ[K] z)) = _
  rw [weilPure,map_one,Matrix.map_one _ (map_zero _) (map_one _)]

omit [CharZero K] in
theorem tensorOne {A : Type*} [Ring A] [Algebra K A] {b c : K}
    (e : Quad b ≃ₐ[K] Quad c) (x : A) :
    Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[K] A) e (x ⊗ₜ[K] 1) =
      x ⊗ₜ[K] (1 : Quad c) := by
  change x ⊗ₜ[K] e 1 = _
  rw [map_one]

set_option maxHeartbeats 900000 in
theorem sixLeft (x : quaternionBlock (frame D)) :
    evenSix D ((x ⊗ₜ[K] 1) ⊗ₜ[K] 1) = (block (frame D)).liftHom x := by
  rw [evenSix,AlgEquiv.trans_apply,tensorOne,
    AlgEquiv.trans_apply,Algebra.TensorProduct.assoc_tmul]
  change joined (frame D) (factorThree (shrink (frame D))) (x ⊗ₜ[K] (1 ⊗ₜ[K] 1)) = _
  rw [joined, Algebra.TensorProduct.lift_tmul, ← Algebra.TensorProduct.one_def, map_one,mul_one]

theorem weilPlane (a : (frame D).q 0 = -1) :
    weilMatrix D h k ((frame D).e 0) =
      (matX (-1 : K) ⊗ₖ (1 : MatTwo K)).map (algebraMap K (Quad (-discSix D))) := by
  change weilMatrix D h k (block (frame D)).i = _
  rw [← imageI,← sixLeft, weilPure, one_smul]
  change (blockRep (frame D) h (qi _ _) ⊗ₖ blockRep (shrink (frame D)) k 1).map _ = _
  rw [blockI,map_one,a]

end KugaSatakeCliffordLifting
