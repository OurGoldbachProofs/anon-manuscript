import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Skew

open Matrix

variable {F : Type*} [Field F] {n : ℕ}

theorem oddSkewZero (h₂ : (2 : F) ≠ 0) (h : Odd n)
    (A : Matrix (Fin n) (Fin n) F) (hA : ∀ i j, A i j + A j i = 0) :
    A.det = 0 := by
  have hT : Aᵀ = -A := by
    ext i j
    exact eq_neg_of_add_eq_zero_left (hA j i)
  have he := det_transpose A
  rw [hT, det_neg, Fintype.card_fin, h.neg_one_pow, neg_one_mul] at he
  apply (mul_eq_zero.mp (show 2 * A.det = 0 from by
    rw [two_mul, ← neg_eq_iff_add_eq_zero, he])).resolve_left h₂

def unitColumn (i : Fin (n+1)) (j : Fin (n+1)) : F := if j = i then 1 else 0

theorem skewUpdateZero (h₂ : (2 : F) ≠ 0) (h : Odd n)
    (A : Matrix (Fin (n+1)) (Fin (n+1)) F) (hA : ∀ i j, A i j + A j i = 0)
    (i : Fin (n+1)) : (A.updateRow i (unitColumn i)).det = 0 := by
  let B := A.updateRow i (unitColumn i)
  have hminor : (B.submatrix i.succAbove i.succAbove).det = 0 := by
    apply oddSkewZero h₂ h
    intro j l
    simp only [B, submatrix_apply, updateRow_apply, Fin.succAbove_ne, ↓reduceIte]
    exact hA _ _
  change B.det = 0
  rw [det_succ_row B i]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j = i
  · rw [hj,hminor,mul_zero]
  · have hzero : B i j = 0 := by simp [B, unitColumn, hj]
    rw [hzero,mul_zero,zero_mul]

theorem skewUpdateDet (h₂ : (2 : F) ≠ 0) (h : Odd n)
    (A : Matrix (Fin (n+1)) (Fin (n+1)) F) (hA : ∀ i j, A i j + A j i = 0)
    (i : Fin (n+1)) : (A.updateRow i (A i + unitColumn i)).det = A.det := by
  have he : A.updateRow i (A i) = A := by
    ext j l
    by_cases hj : j = i <;> simp [updateRow_apply, hj]
  rw [det_updateRow_add, he, skewUpdateZero h₂ h _ hA, add_zero]

theorem skewUpdatePair (A : Matrix (Fin (n+1)) (Fin (n+1)) F)
    (hA : ∀ i j, A i j + A j i = 0) (i j l : Fin (n+1)) :
    let B := A.updateRow i (A i + unitColumn i)
    B j l + B l j = 2 * unitColumn i j * unitColumn i l := by
  dsimp only
  by_cases hj : j = i <;> by_cases hl : l = i <;>
    simp [updateRow_apply, unitColumn, hj, hl]
  · linear_combination hA i i
  · exact hA i l
  · exact hA j i
  · exact hA j l

end NoetherCalogeroMoserAndBrauerObstructions.Skew
