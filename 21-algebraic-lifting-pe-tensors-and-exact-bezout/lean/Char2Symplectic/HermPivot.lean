import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Hermitian
open Matrix
open scoped Classical symmDiff

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- Principal nonsingularity on a set, including the empty principal minor. -/
def Feasible (H : Matrix ι ι K) (X : Set ι) : Prop :=
  (H.submatrix (Subtype.val : X → ι) Subtype.val).det ≠ 0

/-- Coordinates of the graph after exchanging input and output on X. -/
def rows (H : Matrix ι ι K) (X : Set ι) : Matrix ι ι K :=
  Matrix.of fun i j => if i ∈ X then H i j else (1 : Matrix ι ι K) i j

theorem det_rows (H : Matrix ι ι K) (X : Set ι) :
    (rows H X).det = (H.submatrix (Subtype.val : X → ι) Subtype.val).det := by
  let e := Equiv.sumCompl (· ∈ X)
  let B := H.submatrix (Subtype.val : X → ι) (Subtype.val : {i // i ∉ X} → ι)
  have he : reindex e.symm e.symm (rows H X) =
      fromBlocks (H.submatrix (Subtype.val : X → ι) Subtype.val) B 0 1 := by
    ext i j
    cases i with
    | inl i =>
      cases j <;> simp [reindex_apply, e, B, rows, i.property]
    | inr i =>
      cases j with
      | inl j =>
        have hij : i.val ≠ j.val := fun h => i.property (h.symm ▸ j.property)
        simp [reindex_apply, e, rows, i.property, hij]
      | inr j =>
        simp [reindex_apply, e, rows, i.property, Matrix.one_apply, Subtype.ext_iff]
  rw [← det_reindex_self e.symm, he, det_fromBlocks_zero₂₁, det_one, mul_one]

theorem feasible_iff (H : Matrix ι ι K) (X : Set ι) :
    Feasible H X ↔ (rows H X).det ≠ 0 := by
  rw [det_rows]
  rfl

/-- The ordinary principal pivot transform, without row signs. -/
def pivot (H : Matrix ι ι K) (X : Set ι) : Matrix ι ι K :=
  rows H Xᶜ * (rows H X)⁻¹

theorem pivot_graph {H : Matrix ι ι K} {X : Set ι} (hX : Feasible H X) :
    pivot H X * rows H X = rows H Xᶜ := by
  rw [pivot, Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
    ((feasible_iff H X).mp hX)), Matrix.mul_one]

theorem pivot_rows {H : Matrix ι ι K} {X : Set ι} (hX : Feasible H X) (Y : Set ι) :
    rows (pivot H X) Y * rows H X = rows H (X ∆ Y) := by
  ext i j
  by_cases hi : i ∈ Y
  · have h := congrArg (fun M : Matrix ι ι K => M i j) (pivot_graph hX)
    simp only [Matrix.mul_apply] at h ⊢
    simp only [rows, Matrix.of_apply, ite_eq_left hi] at h ⊢
    simpa [Set.mem_symmDiff, hi] using h
  · have h := congrArg (fun M : Matrix ι ι K => M i j)
      (Matrix.one_mul (rows H X))
    simp only [Matrix.mul_apply] at h ⊢
    simpa [rows, Set.mem_symmDiff, hi] using h

theorem pivot_twist {H : Matrix ι ι K} {X : Set ι} (hX : Feasible H X) (Y : Set ι) :
    Feasible (pivot H X) Y ↔ Feasible H (X ∆ Y) := by
  rw [feasible_iff, feasible_iff, ← pivot_rows hX, det_mul, mul_ne_zero_iff,
    and_iff_left ((feasible_iff H X).mp hX)]

def signedRows (H : Matrix ι ι K) (X : Set ι) : Matrix ι ι K :=
  diagonal (fun i => if i ∈ X then (-1 : K) else 1) * H

theorem signedRows_apply (H : Matrix ι ι K) (X : Set ι) (i j : ι) :
    signedRows H X i j = if i ∈ X then -H i j else H i j := by
  by_cases h : i ∈ X <;> simp [signedRows, diagonal_mul, h]

theorem sign_preserves (H : Matrix ι ι K) (X Y : Set ι) :
    Feasible (signedRows H X) Y ↔ Feasible H Y := by
  let D := diagonal fun i : Y => if i.val ∈ X then (-1 : K) else 1
  have hd : D.det ≠ 0 := by
    rw [show D = _ from rfl, det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    split <;> simp
  unfold Feasible
  have h : (signedRows H X).submatrix (Subtype.val : Y → ι) (Subtype.val : Y → ι) =
      D * H.submatrix (Subtype.val : Y → ι) (Subtype.val : Y → ι) := by
    ext i j
    by_cases hi : i.val ∈ X <;> simp [signedRows_apply, D, diagonal_mul, hi]
  rw [h, det_mul, mul_ne_zero_iff, and_iff_right hd]

variable [StarRing K]

theorem balance {H : Matrix ι ι K} (h : H.IsHermitian) (X : Set ι) :
    (rows H X)ᴴ * signedRows (rows H Xᶜ) X =
      (signedRows (rows H Xᶜ) X)ᴴ * rows H X := by
  have he : H - Hᴴ = 0 := sub_eq_zero.mpr h.symm
  have hr : (rows H X)ᴴ * signedRows (rows H Xᶜ) X -
      (signedRows (rows H Xᶜ) X)ᴴ * rows H X =
      (1 : Matrix ι ι K)ᴴ * H - Hᴴ * 1 := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k ∈ X <;>
      simp [signedRows_apply, rows, hk, sub_eq_add_neg, add_comm]
  apply sub_eq_zero.mp
  simpa [hr] using he

theorem signed_pivot_hermitian {H : Matrix ι ι K} (h : H.IsHermitian)
    {X : Set ι} (hX : Feasible H X) : (signedRows (pivot H X) X).IsHermitian := by
  have hx := isUnit_iff_ne_zero.mpr ((feasible_iff H X).mp hX)
  have hsp : signedRows (pivot H X) X = signedRows (rows H Xᶜ) X * (rows H X)⁻¹ := by
    rw [signedRows, pivot, ← Matrix.mul_assoc, signedRows]
  rw [hsp, Matrix.IsHermitian, conjTranspose_mul]
  have hq := congrArg (fun M : Matrix ι ι K => (rows H X)⁻¹ᴴ * M * (rows H X)⁻¹)
    (balance h X)
  have hu : (rows H X)⁻¹ᴴ * (rows H X)ᴴ = 1 := by
    rw [← conjTranspose_mul, mul_nonsing_inv _ hx, conjTranspose_one]
  rw [← Matrix.mul_assoc, hu, Matrix.one_mul, Matrix.mul_assoc _ (_ * _) _,
    Matrix.mul_assoc _ (rows H X) _, mul_nonsing_inv _ hx, Matrix.mul_one] at hq
  exact hq.symm

theorem pivot_hermitian [CharP K 2] {H : Matrix ι ι K} (h : H.IsHermitian)
    {X : Set ι} (hX : Feasible H X) : (pivot H X).IsHermitian := by
  have he : signedRows (pivot H X) X = pivot H X := by
    ext i j
    simp [signedRows_apply, CharTwo.neg_eq]
  exact he ▸ signed_pivot_hermitian h hX

end Char2Symplectic.Hermitian
