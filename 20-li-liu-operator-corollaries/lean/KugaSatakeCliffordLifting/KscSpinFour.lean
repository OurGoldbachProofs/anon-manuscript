import KugaSatakeCliffordLifting.KscSymplectic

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

def matX (a : K) : MatTwo K := !![0,a;1,0]
def matZ (K : Type*) [Field K] : MatTwo K := !![1,0;0,-1]

theorem skewX (a : K) : (matX a)ᵀ * alternator K = -(alternator K * matX a) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matX,alternator,Matrix.mul_apply,Fin.sum_univ_succ]

theorem skewZ (K : Type*) [Field K] : (matZ K)ᵀ * alternator K = -(alternator K * matZ K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matZ,alternator,Matrix.mul_apply,Fin.sum_univ_succ]

theorem firstSkew (m : MatTwo K) (h : mᵀ * alternator K = -(alternator K * m)) :
    (m ⊗ₖ (1 : MatTwo K))ᵀ * symplectic K = -(symplectic K * (m ⊗ₖ (1 : MatTwo K))) := by
  change (mᵀ ⊗ₖ (1 : MatTwo K)ᵀ) * _ = _
  rw [transpose_one,symplectic,← mul_kronecker_mul,← mul_kronecker_mul,h]
  ext i j
  exact neg_mul ((alternator K * m) i.1 j.1) (((1 : MatTwo K)*1) i.2 j.2)

theorem secondSym (m : MatTwo K) (h : mᵀ=m) :
    ((1 : MatTwo K) ⊗ₖ m)ᵀ * symplectic K = symplectic K * ((1 : MatTwo K) ⊗ₖ m) := by
  change ((1 : MatTwo K)ᵀ ⊗ₖ mᵀ) * _ = _
  rw [transpose_one,symplectic, ← mul_kronecker_mul, ← mul_kronecker_mul,h,one_mul,mul_one,mul_one,one_mul]

variable {A : Type*} [Ring A] [Algebra K A] {a b : K}

theorem imageI (p : QuaternionAlgebra.Basis A a 0 b) : p.liftHom (qi a b) = p.i := by
  simp [QuaternionAlgebra.Basis.lift,qi]

theorem imageJ (p : QuaternionAlgebra.Basis A a 0 b) : p.liftHom (qj a b) = p.j := by
  simp [QuaternionAlgebra.Basis.lift,qj]

variable [CharZero K]

def blockRep {n : ℕ} (F : Frame K A (n+2)) (h : F.q (second n) = 1) :
    quaternionBlock F ≃ₐ[K] MatTwo K :=
  quaternionMatrix (F.nz _) (F.nz _) (normMatrix 1 0 (by rw [h]; ring))

theorem blockI {n : ℕ} (F : Frame K A (n+2)) (h : F.q (second n) = 1) :
    blockRep F h (qi _ _) = matX (F.q 0) := imageI (normMatrix 1 0 (by rw [h]; ring))

theorem blockJ {n : ℕ} (F : Frame K A (n+2)) (h : F.q (second n) = 1) :
    blockRep F h (qj _ _) = matZ K := by
  refine (imageJ (normMatrix (a := F.q 0) (b := F.q (second n)) 1 0 (by rw [h]; ring))).trans ?_
  simp [normMatrix,matZ]

variable (D : Orthogonal Q 4)
  (h : (frame D).q (second 2) = 1) (k : (shrink (frame D)).q (second 0) = 1)

def spinMatrix : even Q ≃ₐ[K] FourMat K :=
  (quinary D).symm.trans ((Algebra.TensorProduct.congr (blockRep _ h) (blockRep _ k)).trans
    (Matrix.kroneckerAlgEquiv _ _ K))

theorem spinOnPair (x : quaternionBlock (frame D)) (y : quaternionBlock (shrink (frame D))) :
    spinMatrix D h k ((block (frame D)).liftHom x * (block (shrink (frame D))).liftHom y) =
      blockRep _ h x ⊗ₖ blockRep _ k y := by
  have e : (block (frame D)).liftHom x * (block (shrink (frame D))).liftHom y =
      quinary D (x ⊗ₜ[K] y) := rfl
  rw [e,spinMatrix,AlgEquiv.trans_apply,AlgEquiv.symm_apply_apply]
  rfl

theorem spinOnLeft (x : quaternionBlock (frame D)) :
    spinMatrix D h k ((block (frame D)).liftHom x) = blockRep _ h x ⊗ₖ (1 : MatTwo K) := by
  have e := spinOnPair D h k x 1
  rwa [map_one,mul_one,map_one] at e

theorem spinOnRight (y : quaternionBlock (shrink (frame D))) :
    spinMatrix D h k ((block (shrink (frame D))).liftHom y) = (1 : MatTwo K) ⊗ₖ blockRep _ k y := by
  have e := spinOnPair D h k 1 y
  rwa [map_one,one_mul,map_one] at e

theorem symplecticAdjoint (a : (shrink (frame D)).q 0 = 1) (x : even Q) :
    (spinMatrix D h k x)ᵀ * symplectic K = symplectic K * spinMatrix D h k (revE x) := by
  apply allCompatible D
  · change (spinMatrix D h k ((frame D).e 0))ᵀ * _ = _ * spinMatrix D h k (revE ((frame D).e 0))
    rw [reverseAxis, map_neg,mul_neg]
    change (spinMatrix D h k (block (frame D)).i)ᵀ * _ = -(_ * spinMatrix D h k (block (frame D)).i)
    rw [← imageI, spinOnLeft, blockI]
    exact firstSkew _ (skewX _)
  · change (spinMatrix D h k ((frame D).e (second 2)))ᵀ * _ = _ *
      spinMatrix D h k (revE ((frame D).e (second 2)))
    rw [reverseAxis, map_neg,mul_neg]
    change (spinMatrix D h k (block (frame D)).j)ᵀ * _ = -(_ * spinMatrix D h k (block (frame D)).j)
    rw [← imageJ, spinOnLeft, blockJ]
    exact firstSkew _ (skewZ _)
  · intro j
    change (spinMatrix D h k ((shrink (frame D)).e j))ᵀ * _ = _ *
      spinMatrix D h k (revE ((shrink (frame D)).e j))
    rw [reverseShrink]
    fin_cases j
    · let p := block (shrink (frame D))
      change (spinMatrix D h k p.i)ᵀ * _ = _ * spinMatrix D h k p.i
      rw [← imageI, spinOnRight, blockI, a]
      apply secondSym
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    · let p := block (shrink (frame D))
      change (spinMatrix D h k p.j)ᵀ * _ = _ * spinMatrix D h k p.j
      rw [← imageJ, spinOnRight, blockJ]
      apply secondSym
      ext i j
      fin_cases i <;> fin_cases j <;> rfl

theorem symplecticSpin (a : (shrink (frame D)).q 0 = 1) (g : spinGroup Q) :
    let m := spinMatrix D h k (spinEven g)
    mᵀ * symplectic K * m = symplectic K := by
  apply spinPreserves
  exact symplecticAdjoint D h k a

end KugaSatakeCliffordLifting
