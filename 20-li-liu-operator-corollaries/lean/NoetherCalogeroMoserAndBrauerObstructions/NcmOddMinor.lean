import NoetherCalogeroMoserAndBrauerObstructions.NcmSeparation
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Eval

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

open Matrix
variable {ι : Type*} [LinearOrder ι] [Fintype ι]

theorem integral_odd_skew {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (A : Matrix ι ι R) (h : Aᵀ = -A) (ho : Odd (Fintype.card ι)) :
    A.det = 0 := by
  have p := A.det_transpose
  rw [h, det_neg, ho.neg_one_pow, neg_one_mul] at p
  have q : (2 : R) * A.det = 0 := by rw [two_mul, ← neg_eq_iff_add_eq_zero]; exact p
  exact (mul_eq_zero.mp q).resolve_left (by norm_num)

theorem odd_skew_zero {K : Type*} [Field K] (A : Matrix ι ι K)
    (h : Aᵀ = -A) (hd : ∀ i, A i i = 0) (ho : Odd (Fintype.card ι)) :
    A.det = 0 := by
  let U : Matrix ι ι (MvPolynomial (ι × ι) ℤ) :=
    Matrix.of fun i j => if i < j then MvPolynomial.X (i,j) else 0
  let f := MvPolynomial.eval₂Hom (Int.castRingHom K) (fun p : ι × ι => A p.1 p.2)
  have e : f.mapMatrix (U - Uᵀ) = A := by
    ext i j
    have ha : A j i = -A i j := congrArg (fun B => B i j) h
    rcases lt_trichotomy i j with p|p|p
    · simp [f, U, Function.swap, p, not_lt.mpr p.le]
    · subst j; simp [U, hd, Function.swap]
    · simp [f, U, Function.swap, p, not_lt.mpr p.le, ha]
  rw [← e, ← RingHom.map_det, integral_odd_skew _ (by simp) ho, map_zero]

theorem odd_spectral_det {K : Type*} [Field K] (x : ι → K) (ho : Odd (Fintype.card ι)) :
    (spectral x).det = 0 := by
  rw [spectral_product, odd_skew_zero _ (lax_skew x) (lax_diag x) ho, zero_mul]

end NoetherCalogeroMoserAndBrauerObstructions
