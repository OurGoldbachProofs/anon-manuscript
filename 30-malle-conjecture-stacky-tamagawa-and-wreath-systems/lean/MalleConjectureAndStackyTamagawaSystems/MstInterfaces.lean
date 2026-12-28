import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

/-- Labels for continuous permutation representations up to permutation isomorphism.
The height is supplied by the counting problem. -/
structure FieldCatalogue (k : Type) [Field k] [NumberField k] {n : ℕ}
    (G : Subgroup (Equiv.Perm (Fin n))) (E : Type) where
  transitive : ∀ i j : Fin n, ∃ g ∈ G, g i = j
  rep : E → Field.absoluteGaloisGroup k →* Equiv.Perm (Fin n)
  image : ∀ x, (rep x).range = G
  continuity : ∀ x g, IsOpen {σ | rep x σ = g}
  separates : ∀ x y, (∃ t, ∀ σ, t * rep x σ * t⁻¹ = rep y σ) → x = y
  complete : ∀ f : Field.absoluteGaloisGroup k →* Equiv.Perm (Fin n),
    f.range = G → (∀ g, IsOpen {σ | f σ = g}) →
    ∃ x t, ∀ σ, t * rep x σ * t⁻¹ = f σ
  height : E → ℕ
  positive : ∀ x, 0 < height x
  bounded : ∀ X : ℝ, {x | (height x : ℝ) ≤ X}.Finite

noncomputable def FieldCount {k : Type} [Field k] [NumberField k] {n : ℕ}
    {G : Subgroup (Equiv.Perm (Fin n))} {E : Type} (F : FieldCatalogue k G E)
    (removed : Set E) (X : ℝ) : ℕ :=
  ({x | (F.height x : ℝ) ≤ X} \ removed).ncard

noncomputable def malleScale (a : ℝ) (b : ℕ) (X : ℝ) : ℝ :=
  X ^ a * Real.log X ^ (b - 1)

def MalleAsymptotic (N : ℝ → ℝ) (a : ℝ) (b : ℕ) (c : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧
    Filter.Tendsto (fun X => N X / malleScale a b X) Filter.atTop (nhds c)

noncomputable def summatoryCount (u : ℕ → ℝ) (X : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, u n

/-- The numerator extends analytically through the entire convergence line. -/
def regularizedSeries (u : ℕ → ℝ) (a : ℝ) (b : ℕ) (R : ℂ → ℂ) : Prop :=
  (∀ z : ℂ, a ≤ z.re → AnalyticAt ℂ R z) ∧
  ∀ z : ℂ, a < z.re → LSeriesSummable (fun n => (u n : ℂ)) z ∧
    R z = (z - (a : ℂ)) ^ b * LSeries (fun n => (u n : ℂ)) z

def TauberianEulerTransfer : Prop :=
  ∀ (u : ℕ → ℝ) (a : ℝ) (b : ℕ) (R : ℂ → ℂ) (c : ℝ),
    u 0 = 0 → (∀ n, 0 ≤ u n) → 0 < a → 0 < b → 0 < c →
    regularizedSeries u a b R → R a = (c : ℂ) →
    Filter.Tendsto (fun X => summatoryCount u X / malleScale a b X)
      Filter.atTop (nhds (c / (a * (Nat.factorial (b - 1) : ℝ))))

/-- The size and the orthogonal locus refer to the same marked group. -/
def BrauerManinWeighting {P B : Type*} [Fintype B] (pairing : B → P → AddCircle (1 : ℚ))
    (mass : Set P → ℝ) (W : Set P) (spectral : ℝ) : Prop :=
  spectral = Fintype.card B * mass {x | x ∈ W ∧ ∀ β, pairing β x = 0}

def DirichletGRH : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (z : ℂ),
    0 < z.re → z.re < 1 → DirichletCharacter.LFunction χ z = 0 → z.re = 1/2

def FiberedClassGroupMoment {I : Type*} (D torsion : I → ℕ) (θ : ℝ) : Prop :=
  (∀ X : ℝ, {i | (D i : ℝ) ≤ X}.Finite) ∧
  ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X → ∀ s : Finset I, (∀ i ∈ s, (D i : ℝ) ≤ X) →
    (∑ i ∈ s, (torsion i : ℝ)) ≤ C * X ^ θ

end MalleConjectureAndStackyTamagawaSystems
