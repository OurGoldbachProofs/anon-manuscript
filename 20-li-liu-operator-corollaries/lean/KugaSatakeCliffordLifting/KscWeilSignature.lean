import KugaSatakeCliffordLifting.KscWeilMatrix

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
open scoped Kronecker

def complexBlock : FourMat ℂ := matX (-1 : ℂ) ⊗ₖ (1 : MatTwo ℂ)

theorem complexRows (w : Fin 2 × Fin 2 → ℂ) (j : Fin 2) :
    complexBlock.mulVecLin w (0,j) = -w (1,j) ∧ complexBlock.mulVecLin w (1,j) = w (0,j) := by
  fin_cases j <;> simp [complexBlock,matX,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    Fin.sum_univ_succ,Matrix.one_apply]

def eigenRows (z : ℂ) : Module.End.eigenspace complexBlock.mulVecLin z →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun w j := w.val (1,j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem weightRank (z : ℂ) (hz : z*z = -1) :
    Module.finrank ℂ (Module.End.eigenspace complexBlock.mulVecLin z) = 2 := by
  have entry (v : Module.End.eigenspace complexBlock.mulVecLin z) (j) :
      v.val (0,j) = z * v.val (1,j) := by
    have e := congrFun (Module.End.mem_eigenspace_iff.mp v.property) (1,j)
    rw [(complexRows _ _).2] at e
    exact e
  have hb : Function.Bijective (eigenRows z) := by
    constructor
    · intro x y e
      apply Subtype.ext
      funext ⟨i,j⟩
      have h : x.val (1,j) = y.val (1,j) := congrFun e j
      fin_cases i
      · exact (entry x j).trans ((congrArg (z*·) h).trans (entry y j).symm)
      · exact h
    · intro u
      let v : Fin 2 × Fin 2 → ℂ := fun p => if p.1 = 0 then z * u p.2 else u p.2
      refine ⟨⟨v,Module.End.mem_eigenspace_iff.mpr ?_⟩,rfl⟩
      funext ⟨i,j⟩
      fin_cases i
      · exact (complexRows v j).1.trans
          (show -u j = z*(z*u j) by rw [← mul_assoc,hz,neg_one_mul])
      · exact (complexRows v j).2
  rw [(LinearEquiv.ofBijective _ hb).finrank_eq,Module.finrank_pi,Fintype.card_fin]

variable [CharZero K] (D : Orthogonal Q 5)
  (h : (frame D).q (second 3) = 1) (k : (shrink (frame D)).q (second 1) = 1)

theorem weilSignature (a : (frame D).q 0 = -1) (σ : Quad (-discSix D) →+* ℂ) :
    let j := (weilMatrix D h k ((frame D).e 0)).map σ
    Module.finrank ℂ (Module.End.eigenspace j.mulVecLin Complex.I) = 2 ∧
    Module.finrank ℂ (Module.End.eigenspace j.mulVecLin (-Complex.I)) = 2 := by
  have he : (weilMatrix D h k ((frame D).e 0)).map σ = complexBlock := by
    rw [weilPlane D h k a]
    ext ⟨i,j⟩ ⟨u,v⟩
    fin_cases i <;> fin_cases u <;> simp [complexBlock,matX,Matrix.one_apply]
    split <;> simp
  rw [he]
  exact ⟨weightRank _ Complex.I_mul_I,weightRank _ (by rw [neg_mul_neg, Complex.I_mul_I])⟩

end KugaSatakeCliffordLifting
