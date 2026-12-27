import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace QuadraticFormsAndSpinorGenera

namespace Window
noncomputable section

/-- A residue class in the Galois group of the eighth cyclotomic field. -/
def primes (a t : ℕ) : Finset ℕ :=
  (Finset.range (t+1)).filter (fun p => p.Prime ∧ p % 8 = a)

def theta (a t : ℕ) : ℝ := ∑ p ∈ primes a t, Real.log (p : ℝ)

/-- A generous explicit Chebotarev error after removal of higher prime powers. -/
def error (X : ℕ) : ℝ := 400 * Real.sqrt X * Real.log (16 * (X : ℝ)) ^ 2

/-- Two endpoint bounds, used only for residues 3 and 5 modulo eight. -/
def Endpoints (a X H : ℕ) : Prop :=
  ∀ t : ℕ, t = X ∨ t = X+H → |4 * theta a t - (t : ℝ)| ≤ error X

/-- The length must pay for two endpoint errors and the requested number of primes. -/
def Room (k X H : ℕ) : Prop :=
  2 ≤ X ∧ H ≤ X ∧ 2 * error X + 4 * k * Real.log ((X : ℝ)+H) ≤ H

end
end Window

namespace Interfaces

/-- A specified threshold for a fixed positive definite integral ternary lattice.
The input predicate means primitive representation by the spinor genus.
The finite set contains all finite anisotropic primes of the quadratic space. -/
def DukeSchulzePillot (q : ℤ → ℤ → ℤ → ℤ) (primitiveSpinor : ℕ → Prop)
    (bad : Finset ℕ) (B N : ℕ) : Prop :=
  ∀ t : ℕ, N < t → (∀ p ∈ bad, padicValNat p t ≤ B) → primitiveSpinor t →
    ∃ x y z : ℤ, q x y z = t

/-- Isotropy over every completion implies rational isotropy. -/
def HasseMinkowski {ι : Type*} [Fintype ι] (a : ι → ℚ) : Prop :=
  (∃ x : ι → ℝ, x ≠ 0 ∧ ∑ i, (a i : ℝ) * x i ^ 2 = 0) →
  (∀ p : ℕ, ∀ [Fact p.Prime], ∃ x : ι → ℚ_[p], x ≠ 0 ∧
    ∑ i, (a i : ℚ_[p]) * x i ^ 2 = 0) →
  ∃ x : ι → ℚ, x ≠ 0 ∧ ∑ i, a i * x i ^ 2 = 0

/-- The idele quotient for the proper spinor genera of one fixed genus.
The local norm subgroup includes the stabilizers at infinite places. -/
def KneserHsia {J G S : Type*} [CommGroup J] [CommGroup G]
    (principal localNorm : Subgroup J) (artin : J →* G) (orbit : J → S) : Prop :=
  Function.Surjective artin ∧ artin.ker = principal ⊔ localNorm ∧
    Function.Surjective orbit ∧ ∀ j k, orbit j = orbit k ↔ artin j = artin k

/-- Necessary reciprocity for evaluation of Brauer classes on a fixed smooth
degree-four intersection. The place index zero stands for the real place.
A separate geometric input is needed for any sufficiency assertion. -/
def CTSSD {R A B : Type*} (diagonal : R → A)
    (inv : B → A → ℕ →₀ AddCircle (1 : ℚ)) : Prop :=
  ∀ (P : R) (b : B), (inv b (diagonal P)).sum (fun _ v => v) = 0

end Interfaces
end QuadraticFormsAndSpinorGenera
