import ListEdgeColoringPfaffianAndBurnsideSystems.LecConvolutionTranslate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec.Convolution

variable {A B R : Type} [Fintype A] [DecidableEq A] [CommRing R] [IsDomain R]

/-- Each additional multiplication can increase nullity by at most the
nullity of the original matrix. -/
theorem rank_gap (M : Matrix A A R) (n : ℕ) :
    Fintype.card A ≤ (M ^ n).rank + n * (Fintype.card A - M.rank) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    have h := Matrix.rank_mul_ge (M ^ n) M
    omega

theorem rank_defect (M : Matrix A A R) {n : ℕ} (hn : M ^ n = 0) :
    Fintype.card A ≤ n * (Fintype.card A - M.rank) := by
  have h := rank_gap M n
  rwa [hn, Matrix.rank_zero, zero_add] at h

theorem rank_defect_two (M : Matrix A A R) {n : ℕ} (hn : M ^ n = 0)
    (h : n < Fintype.card A) : M.rank + 2 ≤ Fintype.card A := by
  by_contra! ht
  have hh : Fintype.card A - M.rank ≤ 1 := by omega
  have le := (rank_defect M hn).trans (Nat.mul_le_mul_left n hh)
  rw [mul_one] at le
  exact h.not_ge le

variable [Fintype B] [DecidableEq B]

/-- Even higher minors vanish if fewer than the nullity bound rows are
deleted. The row and column selections need not be the same. -/
theorem minor_zero (M : Matrix A A R) {n : ℕ} (hn : M ^ n = 0)
    (h : n * (Fintype.card A - Fintype.card B) < Fintype.card A)
    (r c : B → A) : (M.submatrix r c).det = 0 := by
  by_contra hdet
  have hl := Matrix.rank_submatrix_le M r c
  rw [Matrix.rank_of_det_ne_zero hdet] at hl
  exact h.not_ge ((rank_defect M hn).trans (Nat.mul_le_mul_left n (Nat.sub_le_sub_left hl _)))

theorem cofactor_zero (M : Matrix A A R) {n : ℕ} (hn : M ^ n = 0)
    (h : n < Fintype.card A) (hb : Fintype.card B + 1 = Fintype.card A)
    (r c : B → A) : (M.submatrix r c).det = 0 := by
  apply minor_zero M hn _ r c
  rw [show Fintype.card A - Fintype.card B = 1 by omega, mul_one]
  exact h

end Lec.Convolution
