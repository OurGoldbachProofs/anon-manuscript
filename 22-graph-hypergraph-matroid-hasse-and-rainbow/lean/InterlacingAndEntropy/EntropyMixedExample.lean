module
public import InterlacingAndEntropy.EntropyMixedAssembly

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Mixed
open Finset Matrix


open scoped Matrix.Norms.L2Operator

/-- Sixteen copies of each scaled basis vector, eight in either labelled part. -/
def basisCopies (e : Fin 2 × Fin 2 × Fin 8) (i : Fin 2) : ℝ :=
  if e.1 = i then 1 / 4 else 0

def copyPart (e : Fin 2 × Fin 2 × Fin 8) := e.2.1

theorem basis_energy (e : Fin 2 × Fin 2 × Fin 8) :
    ∑ i, basisCopies e i ^ 2 = 1 / 16 := by
  rw [sum_eq_single e.1]
  · norm_num [basisCopies]
  · intro j _ hj
    simp [basisCopies, hj.symm]
  · simp

theorem basis_frame : ∑ e, vecMulVec (basisCopies e) (basisCopies e) = 1 := by
  ext i j
  simp only [Matrix.sum_apply, vecMulVec_apply, Fintype.sum_prod_type]
  rw [sum_eq_single i]
  · by_cases h : i = j
    · subst j
      norm_num [basisCopies]
    · simp [basisCopies, h]
  · intro k _ hk
    simp [basisCopies, hk]
  · simp

theorem basis_piece (b : Fin 2) :
    piece basisCopies 2 copyPart b =
    (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  simp only [piece, Matrix.sum_apply, vecMulVec_apply, sum_filter, Fintype.sum_prod_type]
  rw [sum_eq_single i]
  · rw [sum_eq_single b]
    · by_cases h : i = j
      · subst j
        norm_num [copyPart, basisCopies, Matrix.smul_apply]
      · simp [copyPart, basisCopies, h]
    · intro k _ hk
      simp [copyPart, hk]
    · simp
  · intro k _ hk
    simp [basisCopies, hk]
  · simp

theorem basis_piece_norm (b : Fin 2) :
    ‖piece basisCopies 2 copyPart b‖ = 1 / 2 ∧
    ‖piece basisCopies 2 copyPart b‖ ≤ (1 / Real.sqrt 2 + Real.sqrt (1/16)) ^ 2 ∧
    (1 / Real.sqrt 2 + Real.sqrt (1/16)) ^ 2 < 1 := by
  rw [basis_piece, norm_smul, norm_one, mul_one, Real.norm_eq_abs, abs_of_pos (by norm_num),
    normalize_two (by norm_num)]
  have h : Real.sqrt (2 * (1 / 16)) < 7/16 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  exact ⟨rfl, by linarith [Real.sqrt_nonneg (2 * (1 / 16))], by linarith⟩

end InterlacingAndEntropy.Mixed
