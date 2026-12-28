import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

/-- The Riemann hypothesis for Dirichlet L-functions in the critical strip. -/
def DirichletGRH : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2

def Realizes (G : Type) [Group G] (S : Finset ℕ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E),
    IsGalois ℚ E ∧ NumberField.IsTotallyReal E ∧
    Nonempty ((E ≃ₐ[ℚ] E) ≃* G) ∧ (NumberField.discr E).natAbs.primeFactors = S

def KroneckerWeberTameLowerBound (p : ℕ) : Prop :=
  ∀ (G : Type) [Group G] [Finite G], IsPGroup p G →
    ∀ S : Finset ℕ, p ∉ S → Realizes G S → Group.rank (Group.Abelianization G) ≤ S.card

def TameSupport (p : ℕ) (S : Finset ℕ) : Prop :=
  p ∉ S ∧ ∀ q ∈ S, Nat.Prime q ∧ q ≡ 1 [MOD p]

/-- Evaluation of fixed lifts of local Frobenius elements on an inertia tuple. -/
abbrev FrobeniusWords (I : Type) :=
  ∀ (G : Type) [Group G] [Finite G], (I → G) → I → G

/-- A sufficient direction of a marked presentation. The sign word is essential at two. -/
def TameKochShafarevichPresentation {I : Type} [Fintype I] (p : ℕ)
    (q : I → ℕ) (F : FrobeniusWords I)
    (sign : ∀ (G : Type) [Group G] [Finite G], (I → G) → G) : Prop :=
  Function.Injective q ∧ TameSupport p (Finset.univ.image q) ∧
  ∀ (G : Type) [Group G] [Finite G], IsPGroup p G →
    ∀ x : I → G, Subgroup.closure (Set.range x) = ⊤ →
      (p = 2 → sign G x = 1) →
      (∀ i, F G x i * x i * (F G x i)⁻¹ = x i ^ q i) →
      ∃ S ⊆ Finset.univ.image q, Realizes G S

/-- A specified higher coefficient constraint. The functions encode admissible word images. -/
def HigherMasseyTameRealization {I G : Type} [Group G] [Finite G]
    (F : FrobeniusWords I) (x : I → G) (allowed : I → Set G) : Prop :=
  ∀ i, F G x i ∈ allowed i

def ShortWindow (N : ℕ) (η : ℝ) (q : ℕ) : Prop :=
  0 < η ∧ (q : ℝ) ≤ (N : ℝ) ^ η

/-- A single compatible class, with all size and exclusion conditions explicit.
The discriminant and degree belong to the governing extension.
The predicate on primes specifies the Frobenius condition. -/
def EffectiveGRHChebotarevTame (p : ℕ) (S : Finset ℕ) (D n : ℕ)
    (inClass : ℕ → Prop) : Prop :=
  ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ q ∉ S ∧ q ≡ 1 [MOD p] ∧ inClass q ∧
    (q : ℝ) ≤ (4 * Real.log D + 5 / 2 * n + 5)^2

/-- Nonvanishing in degree n means nonvanishing for some discrete p-primary module. -/
def HasDimensionTwo (nonzero : ℕ → Prop) : Prop :=
  nonzero 2 ∧ ∀ n, 2 < n → ¬ nonzero n

/-- The presentation predicate identifies the denominator and the actual series of
the initial algebra. At two it must refer to the quotient with real places split. -/
def LabuteAnickMildCohomologicalDimTwo (p : ℕ)
    (presented : Finset ℕ → PowerSeries ℤ → PowerSeries ℤ → Prop)
    (mild : Finset ℕ → Prop) (cohom : Finset ℕ → ℕ → Prop) : Prop :=
  ∀ S, TameSupport p S → ∀ D H, presented S D H → D * H = 1 →
    mild S ∧ HasDimensionTwo (cohom S)

end LabuteMildnessAndTameGaloisSystems

end
