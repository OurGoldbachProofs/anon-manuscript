import ZariskiCancellationCharZeroDimThree.ZczTBase
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Polynomial.UniqueFactorization

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Rees

noncomputable section

variable (k : Type) [Field k]

/-- Primitivity in the z-direction follows from one point on the hyperplane x = 0
where the constant term is nonzero. -/
theorem rees_primitive {σ : Type} (i : σ) (b : MvPolynomial σ k) (v : σ → k)
    (hi : v i = 0) (hv : MvPolynomial.aeval v b ≠ 0) :
    Prime (Polynomial.C (MvPolynomial.X i ^ 2) * Polynomial.X -
      Polynomial.C b) := by
  have hx : Prime (MvPolynomial.X i : MvPolynomial σ k) := MvPolynomial.prime_X
  have hr : IsRelPrime (MvPolynomial.X i) b := by
    apply hx.irreducible.isRelPrime_iff_not_dvd.mpr
    rintro ⟨q, rfl⟩
    exact hv (by rw [map_mul, MvPolynomial.aeval_X, hi, zero_mul])
  rw [sub_eq_add_neg, ← map_neg]
  exact UniqueFactorizationMonoid.irreducible_iff_prime.mp
    (Polynomial.irreducible_C_mul_X_add_C (pow_ne_zero _ hx.ne_zero) hr.pow_left.neg_right)

/-- Single out the linear variable by moving it to index zero. -/
def rees_split (n : ℕ) (j : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1)) k ≃ₐ[k] Polynomial (MvPolynomial (Fin n) k) :=
  (MvPolynomial.renameEquiv k (Equiv.swap j 0)).trans (MvPolynomial.finSuccEquiv k n)

theorem rees_split_zero {n : ℕ} (j : Fin (n + 1)) :
    rees_split k n j (MvPolynomial.X j) = Polynomial.X := by
  rw [rees_split, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
    Equiv.swap_apply_left, MvPolynomial.finSuccEquiv_X_zero]

theorem rees_split_succ {n : ℕ} (j i : Fin (n + 1)) (s : Fin n)
    (h : Equiv.swap j 0 i = s.succ) :
    rees_split k n j (MvPolynomial.X i) = Polynomial.C (MvPolynomial.X s) := by
  rw [rees_split, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
    h, MvPolynomial.finSuccEquiv_X_succ]

end

end ZariskiCancellationCharZeroDimThree.Rees
