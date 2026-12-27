import KugaSatakeCliffordLifting.KscAzumaya

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace KugaSatakeCliffordLifting

variable {K A : Type*} [Field K] [Ring A] [Algebra K A] {n : ℕ}

/-- Anticommuting units with scalar squares. -/
structure Frame (K A : Type*) [Field K] [Ring A] [Algebra K A] (n : ℕ) where
  e : Fin n → A
  q : Fin n → K
  sq : ∀ j, e j * e j = q j • 1
  nz : ∀ j, q j ≠ 0
  anti : ∀ i j, i ≠ j → e i * e j = -(e j * e i)

theorem antiCommute {x y z : A} (hx : x*z = -(z*x)) (hy : y*z = -(z*y)) :
    Commute (x*y) z := by
  show x*y*z = z*(x*y)
  rw [mul_assoc, hy, mul_neg, ← mul_assoc, hx, neg_mul, neg_neg, mul_assoc]

theorem pairProduct {x y : A} {a b : K} (hx : x*x = a • (1 : A)) (hy : y*y = b • (1 : A))
    (h : y*x = -(x*y)) : x*y*(x*y) = (-(a*b)) • (1 : A) := by
  rw [← mul_assoc, mul_assoc x y x, h, mul_neg, ← mul_assoc, hx, smul_mul_assoc, one_mul,
    neg_mul, smul_mul_assoc, hy, smul_smul, neg_smul]

variable (F : Frame K A (n+2))

def second (n : ℕ) : Fin (n+2) := Fin.succ 0

def block : QuaternionAlgebra.Basis A (F.q 0) 0 (F.q (second n)) where
  i := F.e 0
  j := F.e (second n)
  k := F.e 0 * F.e (second n)
  i_mul_i := by rw [F.sq, zero_smul, add_zero]
  j_mul_j := F.sq _
  i_mul_j := rfl
  j_mul_i := by rw [zero_smul, zero_sub, F.anti (second n) 0 (Fin.succ_ne_zero _)]

def axis (j : Fin n) := F.e j.succ.succ

def twist : K := -(F.q 0 * F.q (second n))

theorem twistNZ : twist F ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (F.nz _) (F.nz _))

theorem blockSquare : (block F).k * (block F).k = twist F • (1 : A) := by
  rw [QuaternionAlgebra.Basis.k_mul_k, twist, neg_smul]

theorem axisI (j : Fin n) : axis F j * (block F).i = -((block F).i * axis F j) :=
  F.anti _ _ (Fin.succ_ne_zero _)

theorem axisJ (j : Fin n) : axis F j * (block F).j = -((block F).j * axis F j) :=
  F.anti _ _ (by simp only [second, Ne, Fin.succ_inj]; exact Fin.succ_ne_zero _)

theorem kAxis (j : Fin n) : Commute (block F).k (axis F j) :=
  antiCommute (F.anti _ _ (Ne.symm (Fin.succ_ne_zero _))) (F.anti _ _ (by simp only [second, Ne, Fin.succ_inj]; exact Ne.symm (Fin.succ_ne_zero _)))

theorem twoBlocks (i j : Fin n) :
    (block F).k * axis F i * ((block F).k * axis F j) = twist F • (axis F i * axis F j) := by
  rw [← mul_assoc, mul_assoc _ (axis F i), ← (kAxis F i).eq, ← mul_assoc, blockSquare,
    smul_mul_assoc, one_mul, smul_mul_assoc]

def shrink : Frame K A n where
  e i := (block F).k * axis F i
  q i := twist F * F.q i.succ.succ
  sq i := by rw [twoBlocks, axis, F.sq, smul_smul]
  nz i := mul_ne_zero (twistNZ F) (F.nz _)
  anti i j h := by
    rw [twoBlocks, twoBlocks, axis, axis, F.anti _ _ (by simpa using h), smul_neg]

theorem commuteI (j : Fin n) : Commute ((shrink F).e j) (block F).i := by
  change (block F).k * axis F j * (block F).i = (block F).i * ((block F).k * axis F j)
  rw [mul_assoc, axisI, mul_neg, ← mul_assoc, ← mul_assoc, QuaternionAlgebra.Basis.k_mul_i,
    QuaternionAlgebra.Basis.i_mul_k, zero_smul, add_zero, neg_smul, neg_mul, neg_neg]

theorem commuteJ (j : Fin n) : Commute ((shrink F).e j) (block F).j := by
  change (block F).k * axis F j * (block F).j = (block F).j * ((block F).k * axis F j)
  rw [mul_assoc, axisJ, mul_neg, ← mul_assoc, ← mul_assoc, QuaternionAlgebra.Basis.k_mul_j,
    QuaternionAlgebra.Basis.j_mul_k, zero_mul, zero_smul, zero_sub, neg_mul]

theorem commuteBlock (z : A) (hi : Commute z (block F).i) (hj : Commute z (block F).j)
    (x : Quat (F.q 0) (F.q (second n))) : Commute z ((block F).liftHom x) := by
  have hk : Commute z (block F).k := by rw [← (block F).i_mul_j]; exact hi.mul_right hj
  have hs : Commute z (algebraMap K A x.re) := (Algebra.commutes x.re z).symm
  exact ((hs.add_right (hi.smul_right x.imI)).add_right
    (hj.smul_right x.imJ)).add_right (hk.smul_right x.imK)

theorem blockContains : (block F).i ∈ (block F).liftHom.range ∧
    (block F).j ∈ (block F).liftHom.range := by
  rw [QuaternionAlgebra.Basis.range_liftHom]
  exact ⟨Algebra.subset_adjoin (by simp), Algebra.subset_adjoin (by simp)⟩

end KugaSatakeCliffordLifting
