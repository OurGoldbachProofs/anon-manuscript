import AlgebraicLifting.CharTwo.EvenQIdentity
import AlgebraicLifting.CharTwo.Principal

/-! # Transfer at the endpoint rank q

If a degree-at-most-q pencil vanishes on the entire base field, its
determinant is a constant multiple of X^q − X. The rank-one correction
annihilates precisely this remaining obstruction.
-/

noncomputable section

namespace AlgebraicLifting.CharTwo.Transfer.EvenQ

open Matrix Polynomial Finset

variable {ι R K F : Type} [CommRing R] [Field K] [Fintype K] [CharP K 2] [Field F]

theorem correction_vanishes [CharP F 2] (f : K →+* F) (P : F[X])
    (hd : P.natDegree ≤ Fintype.card K) (hz : ∀ a, eval (f a) P = 0) :
    P + (X ^ Fintype.card K + X) * derivative P = 0 := by
  let q := Fintype.card K
  let g : F[X] := X ^ q - X
  have hq : 1 < q := Fintype.one_lt_card
  have hm : g.Monic := (monic_X_pow q).sub_of_left (by
    rw [degree_X, degree_X_pow]
    exact_mod_cast hq)
  have hg : g.natDegree = q := natDegree_X_pow_sub_X hq
  have h₁ : g ≠ 1 := by
    intro h
    rw [h, natDegree_one] at hg
    omega
  have hr : P %ₘ g = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ f.injective ?_
      ((natDegree_modByMonic_lt P hm h₁).trans_eq hg)
    intro a
    rw [modByMonic_eq_sub_mul_div, eval_sub, hz, eval_mul]
    simp [g, q, ← map_pow, FiniteField.pow_card]
  have he : P = g * C ((P /ₘ g).coeff 0) := by
    rw [modByMonic_eq_sub_mul_div, sub_eq_zero] at hr
    exact hr.trans (congrArg (g * ·) (eq_C_of_natDegree_eq_zero
      (by rw [natDegree_divByMonic P hm, hg]; exact Nat.sub_eq_zero_of_le hd)))
  have hcast : (q : F) = 0 := by
    obtain ⟨e, _, h⟩ := FiniteField.card K 2
    change q = 2 ^ (e : ℕ) at h
    exact (CharP.cast_eq_zero_iff F 2 _).mpr (h.symm ▸ dvd_pow_self _ e.ne_zero)
  have hder : derivative g = 1 := by
    rw [show g = X ^ q - X from rfl, derivative_sub, derivative_X_pow, hcast,
      map_zero, zero_mul, derivative_X, zero_sub, CharTwo.neg_eq]
  have heq : X ^ Fintype.card K + X = g := (CharTwo.sub_eq_add _ _).symm
  rw [heq, he, derivative_mul, hder, derivative_C, mul_zero, add_zero, one_mul,
    CharTwo.add_self_eq_zero]

def rootDiag (B : Matrix ι ι K) (i : ι) := (frobeniusEquiv K 2).symm (B i i)

theorem rootDiag_sq (B : Matrix ι ι K) (i : ι) : rootDiag B i ^ 2 = B i i :=
  (frobeniusEquiv K 2).apply_symm_apply _

def correction (f : K →+* R) (B : Matrix ι ι K) (z : R) : Matrix ι ι R :=
  z • B.map f + (z ^ Fintype.card K + z) • vecMulVec (f ∘ rootDiag B) (f ∘ rootDiag B)

theorem correction_symm (f : K →+* R) {B : Matrix ι ι K} (hb : Bᵀ = B) (z : R) :
    (correction f B z)ᵀ = correction f B z := by
  ext i j
  simp [correction, Matrix.vecMulVec_apply, mul_comm (f (rootDiag B j)),
    show B j i = B i j from congrArg (fun T => T i j) hb]

variable [Fintype ι] [DecidableEq ι]

theorem correction_eval (f : K →+* R) (B : Matrix ι ι K) (b : K) :
    correction f B (f b) = f.mapMatrix (b • B) := by
  have e : f b ^ Fintype.card K + f b = 0 := by
    rw [← map_pow, FiniteField.pow_card, ← map_add, CharTwo.add_self_eq_zero, map_zero]
  ext i j
  simp [correction, e]

theorem eval_linear (A B : Matrix ι ι F) (x : F) :
    eval x (linear A B).det = (A + x • B).det := by
  change evalRingHom x (linear A B).det = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [linear]
  rw [mul_comm]

theorem transfer_det [CharP F 2] (f : K →+* F) (A : Matrix ι ι F) (ha : Aᵀ = A)
    (B : Matrix ι ι K) (hb : Bᵀ = B) (hr : B.rank ≤ Fintype.card K) (z : F)
    (hz : ∀ b : K, (A + f.mapMatrix (b • B)).det = 0) :
    (A + correction f B z).det = 0 := by
  let T := f.mapMatrix B
  let d := f ∘ rootDiag B
  have ht : Tᵀ = T := congrArg f.mapMatrix hb
  have hd (i : ι) : d i ^ 2 = T i i := by
    change f (rootDiag B i) ^ 2 = f (B i i)
    rw [← map_pow, rootDiag_sq]
  have hlin : (linear A T).det.natDegree ≤ Fintype.card K := by
    apply (degree_linear A T).trans
    rwa [show T.rank = B.rank from map_rank f B hb]
  have hzero (b : K) : eval (f b) (linear A T).det = 0 := by
    rw [eval_linear, show f b • T = f.mapMatrix (b • B) by ext; simp [T]]
    exact hz b
  have e := (evenQIdentity A T ha ht d hd (Fintype.card K)).trans
    (correction_vanishes f _ hlin hzero)
  have he := congrArg (evalRingHom z) e
  rw [RingHom.map_det, map_zero] at he
  rw [← he]
  congr 1
  ext i j
  simp [correction, linear, T, d, vecMulVec_apply, add_assoc, mul_comm z]

theorem transfer_rank [CharP F 2] (f : K →+* F) (A : Matrix ι ι F) (ha : Aᵀ = A)
    (B : Matrix ι ι K) (hb : Bᵀ = B) (hr : B.rank ≤ Fintype.card K) (z : F) :
    ∃ b : K, (A + correction f B z).rank ≤ (A + f.mapMatrix (b • B)).rank := by
  obtain ⟨P, hp, hd⟩ := principal (A + correction f B z)
    (by rw [transpose_add, ha, correction_symm f hb])
  let e := (Subtype.val : ↥P → ι)
  have hex : ∃ b : K, ((A + f.mapMatrix (b • B)).submatrix e e).det ≠ 0 := by
    by_contra! hz
    exact hd (transfer_det f (A.submatrix e e) (by rw [transpose_submatrix, ha])
      (B.submatrix e e) (by rw [transpose_submatrix, hb])
      ((B.rank_submatrix_le e e).trans hr) z hz)
  obtain ⟨b, h⟩ := hex
  exact ⟨b, by simpa only [Fintype.card_coe, hp] using minor_le _ e h⟩

end AlgebraicLifting.CharTwo.Transfer.EvenQ
