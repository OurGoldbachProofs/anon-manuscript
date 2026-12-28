import ZariskiCancellationCharZeroDimThree.ZczLLeibniz
import Mathlib.Algebra.Polynomial.Module.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- Apply a linear map to polynomial coefficients, preserving exponents. -/
noncomputable def lndLiftLinear (D : Derivation k A A) : Polynomial A →ₗ[k] Polynomial A :=
  PolynomialModule.equivPolynomial.toLinearMap.comp
    ((PolynomialModule.map k D.toLinearMap).comp
      PolynomialModule.equivPolynomial.symm.toLinearMap)

theorem lndLiftLinear_monomial (D : Derivation k A A) (i : ℕ) (a : A) :
    lndLiftLinear D (Polynomial.monomial i a) = Polynomial.monomial i (D a) := by
  ext j
  change D ((Polynomial.monomial i a).coeff j) = (Polynomial.monomial i (D a)).coeff j
  simp [Polynomial.coeff_monomial, Finsupp.single_apply, apply_ite D]

/-- Horizontal extension, with zero derivative on the cylinder variable. -/
noncomputable def horizontalLnd (D : Derivation k A A) :
    Derivation k (Polynomial A) (Polynomial A) :=
  Derivation.mk' (lndLiftLinear D) (by
    intro p q
    simp only [smul_eq_mul]
    induction p using Polynomial.induction_on' with
    | add p r hp hr =>
      rw [add_mul, map_add, map_add, add_mul, mul_add, hp, hr, add_add_add_comm]
    | monomial i a =>
      induction q using Polynomial.induction_on' with
      | add q r hq hr =>
        rw [mul_add, map_add, map_add, mul_add, add_mul, hq, hr, add_add_add_comm]
      | monomial j b =>
        rw [Polynomial.monomial_mul_monomial, lndLiftLinear_monomial,
          lndLiftLinear_monomial, lndLiftLinear_monomial, Polynomial.monomial_mul_monomial,
          Polynomial.monomial_mul_monomial, D.leibniz, smul_eq_mul, smul_eq_mul, map_add,
          Nat.add_comm j i])

theorem horizontalLnd_monomial (D : Derivation k A A) (i : ℕ) (a : A) :
    horizontalLnd D (Polynomial.monomial i a) = Polynomial.monomial i (D a) :=
  lndLiftLinear_monomial D i a

theorem horizontalLnd_C (D : Derivation k A A) (a : A) :
    horizontalLnd D (Polynomial.C a) = Polynomial.C (D a) := by
  simpa only [Polynomial.monomial_zero_left] using horizontalLnd_monomial D 0 a

theorem horizontalLnd_X (D : Derivation k A A) :
    horizontalLnd D Polynomial.X = 0 := by
  simpa only [Polynomial.monomial_one_one_eq_X, D.map_one_eq_zero, map_zero]
    using horizontalLnd_monomial D 1 1

theorem horizontalLnd_isLND {D : Derivation k A A} (hD : IsLND D) :
    IsLND (horizontalLnd D) := by
  intro p
  induction p using Polynomial.induction_on' with
  | add _ _ hp hq => exact lnd_add_killed hp hq
  | monomial i a =>
    obtain ⟨n, hn⟩ := hD a
    have hc : Function.Semiconj (Polynomial.monomial i) D (horizontalLnd D) :=
      fun x => (horizontalLnd_monomial D i x).symm
    exact ⟨n, by rw [← hc.iterate_right n a, hn, map_zero]⟩

theorem horizontalLnd_ne_zero {D : Derivation k A A} (hD : D ≠ 0) :
    horizontalLnd D ≠ 0 := by
  intro h
  apply hD
  apply Derivation.ext
  intro a
  apply Polynomial.C_injective
  rw [← horizontalLnd_C, h]
  exact (map_zero Polynomial.C).symm

end ZariskiCancellationCharZeroDimThree
