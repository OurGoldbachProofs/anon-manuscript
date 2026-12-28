import ZariskiCancellationCharZeroDimThree.ZczDSurfaces
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.Polynomial.RingDivision

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree.Danielewski

variable {k : Type} [Field k]

theorem relPrime_coeffs (k : Type) [Field k] (n : ℕ) :
    IsRelPrime ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ n)
      (1 - MvPolynomial.X 1 ^ 2) := by
  apply IsRelPrime.pow_left
  apply MvPolynomial.prime_X.irreducible.isRelPrime_iff_not_dvd.mpr
  intro hd
  have e := map_dvd (MvPolynomial.eval (fun _ => (0 : k))) hd
  simp at e

def splitY (k : Type) [Field k] :
    MvPolynomial (Fin 3) k ≃ₐ[k] Polynomial (MvPolynomial (Fin 2) k) :=
  (MvPolynomial.renameEquiv k (Equiv.swap 0 1)).trans (MvPolynomial.finSuccEquiv k 2)

theorem splitY_relation (k : Type) [Field k] (n : ℕ) :
    splitY k (relation k n) =
      Polynomial.C (MvPolynomial.X 0 ^ n) * Polynomial.X +
        Polynomial.C (1 - MvPolynomial.X 1 ^ 2) := by
  have hx : splitY k (MvPolynomial.X 0) = Polynomial.C (MvPolynomial.X 0) := by
    rw [splitY, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
      Equiv.swap_apply_left]
    exact MvPolynomial.finSuccEquiv_X_succ (j := (0 : Fin 2))
  have hy : splitY k (MvPolynomial.X 1) = Polynomial.X := by
    rw [splitY, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
      Equiv.swap_apply_right, MvPolynomial.finSuccEquiv_X_zero]
  have hz : splitY k (MvPolynomial.X 2) = Polynomial.C (MvPolynomial.X 1) := by
    rw [splitY, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
      Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    exact MvPolynomial.finSuccEquiv_X_succ (j := (1 : Fin 2))
  rw [relation, map_sub, map_mul, map_pow, hx, hy, map_sub, map_pow, hz, map_one, map_pow,
    map_sub, map_pow, map_one, sub_eq_add_neg, neg_sub]

theorem relation_prime (k : Type) [Field k] (n : ℕ) : Prime (relation k n) := by
  apply irreducible_iff_prime.mp
  apply (MulEquiv.irreducible_iff (splitY k)).mp
  rw [splitY_relation]
  exact Polynomial.irreducible_C_mul_X_add_C
    (pow_ne_zero _ (MvPolynomial.X_ne_zero _)) (relPrime_coeffs k n)

theorem surface_domain (k : Type) [Field k] (n : ℕ) : IsDomain (Surface k n) := by
  have hp := relation_prime k n
  let : (Ideal.span {relation k n}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  exact Ideal.Quotient.isDomain _

end ZariskiCancellationCharZeroDimThree.Danielewski
