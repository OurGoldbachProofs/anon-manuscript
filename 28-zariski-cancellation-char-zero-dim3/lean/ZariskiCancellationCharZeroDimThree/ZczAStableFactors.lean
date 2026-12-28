import ZariskiCancellationCharZeroDimThree.ZczAPrincipal
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {A : Type*} [CommRing A] [IsDomain A] {σ : Type*}

/-- A divisor of a nonzero coefficient is a coefficient. -/
theorem aeh_divisor_constant {a : A} (ha : a ≠ 0) {p : MvPolynomial σ A}
    (hp : p ∣ MvPolynomial.C a) : ∃ b : A, p = MvPolynomial.C b := by
  have h := MvPolynomial.totalDegree_le_of_dvd_of_isDomain hp (MvPolynomial.C_ne_zero.mpr ha)
  rw [MvPolynomial.totalDegree_C] at h
  exact ⟨_, MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)⟩

/-- Irreducible elements stay irreducible on adjoining any set of variables. -/
theorem aeh_irreducible_constant (σ : Type*) {a : A} (ha : Irreducible a) :
    Irreducible (MvPolynomial.C a : MvPolynomial σ A) := by
  constructor
  · intro hu
    have h := hu.map MvPolynomial.constantCoeff
    rw [MvPolynomial.constantCoeff_C] at h
    exact ha.not_isUnit h
  · intro p q hpq
    obtain ⟨b, rfl⟩ := aeh_divisor_constant ha.ne_zero (show p ∣ MvPolynomial.C a from ⟨q, hpq⟩)
    obtain ⟨c, rfl⟩ := aeh_divisor_constant ha.ne_zero
      (show q ∣ MvPolynomial.C a from ⟨MvPolynomial.C b, hpq.trans (mul_comm _ _)⟩)
    rw [← map_mul] at hpq
    exact (ha.isUnit_or_isUnit (MvPolynomial.C_injective σ A hpq)).imp
      (IsUnit.map MvPolynomial.C) (IsUnit.map MvPolynomial.C)

/-- Factoriality descends from a polynomial algebra. -/
theorem aeh_descend_factorial (σ : Type*) [IsNoetherianRing A]
    [UniqueFactorizationMonoid (MvPolynomial σ A)] : UniqueFactorizationMonoid A where
  irreducible_iff_prime := ⟨fun h => (MvPolynomial.prime_C_iff σ).mp
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp (aeh_irreducible_constant σ h)),
    Prime.irreducible⟩

end ZariskiCancellationCharZeroDimThree
