import AllGenusPrimeTwist.Generic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Restrict a family of switches to the projected space of a Lagrangian relation. -/
namespace AllGenusPrimeTwist.Thin
open Matrix
variable {F : Type} [Field F] {n m : ℕ} {ι : Type}

def cut (P : Matrix (Fin m) (Fin n) F) (D : Mat F m) := Pᵀ * D * P

lemma cut_outer (P : Matrix (Fin m) (Fin n) F) (u v : Col F m) :
    cut P (vecMulVec u v) = vecMulVec (Pᵀ *ᵥ u) (Pᵀ *ᵥ v) := by
  rw [cut,mul_vecMulVec,vecMulVec_mul,← vecMul_transpose Pᵀ v,transpose_transpose]

theorem cut_block (P : Matrix (Fin m) (Fin n) F) {D : Mat F m} (h : block D) :
    block (cut P D) := by
  rcases h with ⟨u,rfl⟩ | ⟨u,v,rfl⟩
  · exact Or.inl ⟨_,cut_outer P _ _⟩
  refine Or.inr ⟨Pᵀ *ᵥ u,Pᵀ *ᵥ v,?_⟩
  rw [cut, Matrix.mul_add, Matrix.add_mul, ← cut, ← cut, cut_outer, cut_outer]

theorem relates [CharP F 2] (P : Matrix (Fin m) (Fin n) F)
    (A : Mat F n) (D : ι → Mat F m) (I : Finset ι) (t : ι → F) (a : Col F n) :
    (pencil A (fun i => cut P (D i)) I t) *ᵥ a = 0 ↔
      Pᵀ *ᵥ ((∑ i ∈ I, t i • D i) *ᵥ (P *ᵥ a)) = A *ᵥ a := by
  have hz (x y : Col F n) : x + y = 0 ↔ x = y := by
    simp only [funext_iff, Pi.add_apply, Pi.zero_apply, CharTwo.add_eq_zero]
  rw [pencil, add_mulVec, hz, mulVec_mulVec, mulVec_mulVec,
    Matrix.mul_sum, Matrix.sum_mul, eq_comm]
  have he (i : ι) : Pᵀ * (t i • D i) * P = t i • cut P (D i) := by
    rw [Matrix.mul_smul,Matrix.smul_mul,cut]
  rw [Finset.sum_congr (show I = I from rfl) (fun i _ => he i)]

theorem isotropic (P : Matrix (Fin m) (Fin n) F)
    {A : Mat F n} (h : A.IsSymm) (a b : Col F n) (v w : Col F m)
    (hv : Pᵀ *ᵥ v = A *ᵥ a) (hw : Pᵀ *ᵥ w = A *ᵥ b) :
    dotProduct w (P *ᵥ a) = dotProduct v (P *ᵥ b) := by
  rw [← dotProduct_transpose_mulVec,hw, ← dotProduct_transpose_mulVec P,hv,
      ← dotProduct_transpose_mulVec A,h]

end AllGenusPrimeTwist.Thin
