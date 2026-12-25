import Char2Symplectic.DirectedCoeff

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Network
open Matrix Finset
variable {K α : Type} [Field K] [CharP K 2] [Fintype K] [DecidableEq α] [Fintype α]

/-- A two-row Laplace expansion converts a local linear coefficient to the
trace plus the coefficient of a scalar change to the smaller network. -/
theorem borderCoeff (hk : 4 < Fintype.card K)
    (L N : Matrix (Fin 2) (Fin 2) K) (R : Matrix (Fin 2) α K)
    (S : Matrix α (Fin 2) K) (D : Matrix α α K) :
    ∑ x : K, x⁻¹ * (fromBlocks (L + x • (1 : Matrix (Fin 2) (Fin 2) K) + x^2 • N)
      R S D).det = (L 0 0 + L 1 1) * D.det + ∑ x : K, x⁻¹ * (D + x • (S * R)).det := by
  let M := fromBlocks (0 : Matrix (Fin 2) (Fin 2) K) 0 S D
  let i : Fin 2 ⊕ α := Sum.inl 0
  let j : Fin 2 ⊕ α := Sum.inl 1
  have hij : i ≠ j := by simp [i,j]
  let row (A : Matrix (Fin 2) (Fin 2) K) (B : Matrix (Fin 2) α K) (k : Fin 2) :=
    (fromBlocks A B S D) (Sum.inl k)
  let e := row 1 0
  let u := row L 0
  let r := row 0 R
  let a := row N 0
  have h₁ (x : K) : fromBlocks (L + x • (1 : Matrix (Fin 2) (Fin 2) K) + x^2 • N)
      R S D = (M.updateRow i (u 0 + r 0 + x • e 0 + x^2 • a 0)).updateRow j
        (u 1 + r 1 + x • e 1 + x^2 • a 1) := by
    ext (k|k) (l|l)
    all_goals try fin_cases k
    all_goals simp [u, r, e, a, row, i, j, M, updateRow_apply]
  have h₂ (x : K) :
      (D + x • (S * R)).det = twoRows M i j (e 0 + x • r 0 + x^2 • (0 : Fin 2 ⊕ α → K))
        (e 1 + x • r 1 + x^2 • (0 : Fin 2 ⊕ α → K)) := by
    have eq : D + x • (S * R) = D - S * (x • R) := by
      rw [Matrix.mul_smul, sub_eq_add_neg]
      ext a b
      simp [CharTwo.neg_eq]
    rw [eq, ← det_fromBlocks_one₁₁, twoRows]
    congr 1
    ext (k|k) (l|l)
    all_goals try fin_cases k
    all_goals simp [r, e, row, i, j, M, updateRow_apply]
  have h₃ : twoRows M i j (e 0) (u 1) = L 1 1 * D.det := by
    have eq : (M.updateRow i (e 0)).updateRow j (u 1) =
        fromBlocks !![1,0; L 1 0,L 1 1] 0 S D := by
      ext (k|k) (l|l)
      all_goals try fin_cases k
      all_goals try fin_cases l
      all_goals simp [u, e, row, i, j, M, updateRow_apply]
    rw [twoRows, eq, det_fromBlocks_zero₁₂]
    simp [Matrix.det_fin_two]
  have h₄ : twoRows M i j (u 0) (e 1) = L 0 0 * D.det := by
    have eq : (M.updateRow i (u 0)).updateRow j (e 1) =
        fromBlocks !![L 0 0,L 0 1; 0,1] 0 S D := by
      ext (k|k) (l|l)
      all_goals try fin_cases k
      all_goals try fin_cases l
      all_goals simp [u, e, row, i, j, M, updateRow_apply]
    rw [twoRows, eq, det_fromBlocks_zero₁₂]
    simp [Matrix.det_fin_two]
  simp only [h₁, h₂]
  change ∑ x : K, x⁻¹ * twoRows M i j (u 0 + r 0 + x • e 0 + x^2 • a 0)
    (u 1 + r 1 + x • e 1 + x^2 • a 1) = _
  rw [twoRowsCoeff hk M hij, twoRowsCoeff hk M hij, firstAdd M hij, h₄]
  unfold twoRows at h₃ ⊢
  rw [det_updateRow_add, h₃]
  ring

end Char2Symplectic.Network
