import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.GroupTheory.SpecificGroups.Alternating

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section

open MvPolynomial

variable (k : Type*) [Field k] (n : ℕ)

/-- The function field of ordered affine configurations. -/
abbrev ratField := FractionRing (MvPolynomial (Fin n) k)

/-- Coordinate functions as elements of the fraction field. -/
def rootVar (i : Fin n) : ratField k n :=
  algebraMap (MvPolynomial (Fin n) k) (ratField k n) (X i)

theorem rootVar_injective : Function.Injective (rootVar k n) :=
  (IsFractionRing.injective (MvPolynomial (Fin n) k) (ratField k n)).comp X_injective

theorem rootVar_ne_zero (i : Fin n) : rootVar k n i ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin n) k) (ratField k n))).2
    (X_ne_zero i)

/-- Variable relabeling extended to fractions. -/
def permEquiv (σ : Equiv.Perm (Fin n)) : ratField k n ≃ₐ[k] ratField k n :=
  IsFractionRing.algEquivOfAlgEquiv (renameEquiv k σ)

theorem permEquiv_polynomial (σ : Equiv.Perm (Fin n)) (p : MvPolynomial (Fin n) k) :
    permEquiv k n σ (algebraMap _ (ratField k n) p) =
      algebraMap _ (ratField k n) (rename σ p) :=
  IsFractionRing.algEquivOfAlgEquiv_algebraMap (renameEquiv k σ) p

def permAction : Equiv.Perm (Fin n) →* (ratField k n ≃ₐ[k] ratField k n) where
  toFun := permEquiv k n
  map_one' := by
    apply AlgEquiv.ext
    intro x
    obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin n) k) x
    simp [permEquiv_polynomial, Equiv.Perm.coe_one]
  map_mul' σ τ := by
    apply AlgEquiv.ext
    intro x
    obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin n) k) x
    simp [permEquiv_polynomial, Equiv.Perm.coe_mul, rename_rename]

theorem permAction_polynomial (σ : Equiv.Perm (Fin n)) (p : MvPolynomial (Fin n) k) :
    permAction k n σ (algebraMap _ (ratField k n) p) =
      algebraMap _ (ratField k n) (rename σ p) := permEquiv_polynomial k n σ p

theorem permAction_rootVar (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    permAction k n σ (rootVar k n i) = rootVar k n (σ i) := by
  simp [rootVar, permAction_polynomial]

theorem permAction_injective : Function.Injective (permAction k n) := by
  intro σ τ h
  apply Equiv.ext
  intro i
  apply rootVar_injective k n
  rw [← permAction_rootVar, ← permAction_rootVar, h]

end

end NoetherCalogeroMoserAndBrauerObstructions
