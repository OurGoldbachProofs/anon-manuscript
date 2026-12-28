import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

/-! Analytic and arithmetic inputs. The window bound concerns rational primes.
The local groups can be absolute Galois groups, with chosen restriction maps.
The obstruction takes values in a common additive group such as a finite dual. -/

def DirichletGRH : Prop :=
  ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (s : ℂ),
    0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2

def DedekindERH (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → NumberField.dedekindZeta K s = 0 → s.re = 1 / 2

noncomputable def primeMass (gate : ℕ → Prop) (x : ℕ) : ℝ := by
  classical
  exact ∑ p ∈ Finset.range (x+1), if Nat.Prime p ∧ gate p then Real.log p else 0

noncomputable def chebError (d D : ℕ) (scale : ℝ) (x : ℕ) : ℝ :=
  Real.sqrt x * ((Real.log x / (2*Real.pi) + 2) * Real.log D +
    ((Real.log x)^2 / (8*Real.pi) + 2) * d + scale * Real.log x)

/-- Endpoint form after removing powers. For a conjugacy class, scale is group
order over class size. The choice of predicate and field must be justified. -/
def EffectiveGRHShortWindow (gate : ℕ → Prop) (d D : ℕ) (scale : ℝ) : Prop :=
  ∀ x : ℕ, 2 ≤ x → |scale * primeMass gate x - x| ≤ chebError d D scale x

def BrauerManinZeroLocus {V X A : Type} [AddCommGroup A] (places : Finset V)
    (localInv : V → X → A) : Set X :=
  {x | ∑ v ∈ places, localInv v x = 0}

def LocalGrunwaldSpec {V Γ G : Type} [Group Γ] [Group G] [TopologicalSpace Γ]
    [TopologicalSpace G] (L : V → Type) [∀ v, Group (L v)]
    (res : ∀ v, L v →* Γ) (prescribed : ∀ v, L v →* G) (ρ : Γ →* G) : Prop :=
  Continuous ρ ∧ Function.Surjective ρ ∧
    ∀ v, ∃ g : G, ∀ s, ρ (res v s) = g * prescribed v s * g⁻¹

/-- Arithmetic input for a fixed local prescription. The candidate must
represent a compatible adelic point, including the prescribed restrictions. -/
def SolvableDescentTransfer {V Γ G X A : Type} [Group Γ] [Group G]
    [TopologicalSpace Γ] [TopologicalSpace G] [AddCommGroup A]
    (L : V → Type) [∀ v, Group (L v)] (res : ∀ v, L v →* Γ)
    (prescribed : ∀ v, L v →* G) (compatible : X → Prop)
    (places : Finset V) (localInv : V → X → A) : Prop :=
  Group.IsSolvable G → ∀ x, compatible x → x ∈ BrauerManinZeroLocus places localInv →
    ∃ ρ, LocalGrunwaldSpec L res prescribed ρ

end SolvableDescentAndGrunwaldSystems
