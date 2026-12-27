module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

/-! Adjacent minors without a nonsingularity hypothesis. -/

namespace Plw

variable {R : Type*} [CommRing R] {d : ℕ}

/-- Move the last row to position zero. The sign is recorded before cancellation. -/
theorem rotateRow (A : Matrix (Fin (d+2)) (Fin (d+2)) R) :
    (-1 : R) ^ d * ((A.submatrix Fin.castSucc Fin.castSucc).updateRow 0
      (fun j => A (Fin.last (d+1)) j.castSucc)).det =
      (A.submatrix Fin.succ Fin.castSucc).det := by
  let B := (A.submatrix Fin.castSucc Fin.castSucc).updateRow 0
    (fun j => A (Fin.last (d+1)) j.castSucc)
  have h : B.submatrix (finRotate (d+1)) id = A.submatrix Fin.succ Fin.castSucc := by
    ext i j
    unfold B
    refine Fin.lastCases ?_ (fun k => ?_) i
    · rw [Matrix.submatrix_apply, finRotate_last, Matrix.updateRow_self]
      rfl
    · have hk : finRotate (d+1) k.castSucc = k.succ := finRotate_of_lt k.isLt
      rw [Matrix.submatrix_apply, hk, Matrix.updateRow_ne (Fin.succ_ne_zero _)]
      rfl
  have e := Matrix.det_permute (finRotate (d+1)) B
  rw [h] at e
  simpa using e.symm

/-- Restrict the first row of the adjugate identity to the first columns. -/
theorem restrictedSum (A : Matrix (Fin (d+2)) (Fin (d+2)) R) :
    (∑ i, A.adjugate 0 i • (fun j : Fin (d+1) => A i j.castSucc)) =
      A.det • (Pi.single (0 : Fin (d+1)) (1 : R)) := by
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Matrix.mul_apply,
    Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply, Pi.single_apply]
  simp [eq_comm]

/-- Desnanot–Jacobi for first and last rows and columns, including singular interiors. -/
theorem desnanotJacobi (A : Matrix (Fin (d+2)) (Fin (d+2)) R) :
    (A.submatrix Fin.succ Fin.succ).det * (A.submatrix Fin.castSucc Fin.castSucc).det =
      A.det * ((A.submatrix Fin.castSucc Fin.castSucc).submatrix Fin.succ Fin.succ).det +
      (A.submatrix Fin.castSucc Fin.succ).det * (A.submatrix Fin.succ Fin.castSucc).det := by
  let B := A.submatrix Fin.castSucc Fin.castSucc
  have e := congrArg (fun v => B.transpose.cramer v 0) (restrictedSum A)
  rw [Fin.sum_univ_castSucc, map_add, map_sum, Pi.add_apply, Finset.sum_apply] at e
  have h : ∀ i : Fin (d+1), (fun j : Fin (d+1) => A i.castSucc j.castSucc) = B i :=
    fun _ => rfl
  simp only [h, map_smul, Pi.smul_apply, smul_eq_mul, Matrix.cramer_transpose_row_self,
    Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Fin.castSucc_zero] at e
  change A.adjugate 0 0 * B.det +
    A.adjugate 0 (Fin.last (d+1)) * (B.transpose.cramer
      (fun j => A (Fin.last (d+1)) j.castSucc) 0) = A.det * B.adjugate 0 0 at e
  simp only [Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_zero, Fin.succAbove_last,
    Fin.val_zero, Fin.val_last, Nat.add_zero, pow_zero, one_mul,
    Matrix.cramer_transpose_apply, pow_succ] at e
  rw [← rotateRow A]
  unfold B at e
  linear_combination e

/-- Matrix order is one more than the usual row label, so the unit row has order zero. -/
def wall (S : ℤ → R) (d : ℕ) (n : ℤ) : R :=
  (Matrix.of (fun i j : Fin d => S (n + (i.val : ℤ) - (j.val : ℤ)))).det

@[simp] theorem wall_zero (S : ℤ → R) (n : ℤ) : wall S 0 n = 1 :=
  Matrix.det_fin_zero

@[simp] theorem wall_one (S : ℤ → R) (n : ℤ) : wall S 1 n = S n := by
  simp [wall]

theorem cross (S : ℤ → R) (d : ℕ) (n : ℤ) :
    wall S (d+1) n ^ 2 =
      wall S d n * wall S (d+2) n + wall S (d+1) (n-1) * wall S (d+1) (n+1) := by
  let A := Matrix.of (fun i j : Fin (d+2) => S (n + (i.val : ℤ) - (j.val : ℤ)))
  have a : (A.submatrix Fin.succ Fin.succ).det = wall S (d+1) n := by
    unfold wall
    congr 1
    ext i j
    simp [A]
    ring_nf
  have b : (A.submatrix Fin.castSucc Fin.succ).det = wall S (d+1) (n-1) := by
    unfold wall
    congr 1
    ext i j
    simp [A]
    ring_nf
  have c : (A.submatrix Fin.succ Fin.castSucc).det = wall S (d+1) (n+1) := by
    unfold wall
    congr 1
    ext i j
    simp [A]
    ring_nf
  have h : ((A.submatrix Fin.castSucc Fin.castSucc).submatrix Fin.succ Fin.succ).det =
      wall S d n := by
    unfold wall
    congr 1
    ext i j
    simp [A]
    ring_nf
  have e := desnanotJacobi A
  rw [a, b, c, h, mul_comm A.det] at e
  rw [sq]
  exact e

end Plw
