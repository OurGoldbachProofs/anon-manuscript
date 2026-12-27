import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveZeroSpacingAndShortPrimes

def ZetaRH : Prop := RiemannHypothesis

def CompletedRH (regular : ℂ → ℂ) : Prop :=
  Differentiable ℂ regular ∧ regular 0 ≠ 0 ∧ regular 1 ≠ 0 ∧
  ∀ z : ℂ, regular z = 0 → z.re = 1 / 2

def ClearedPoles (L : ℂ → ℂ) (a : ℕ) : Prop :=
  ∃ R : ℂ → ℂ, CompletedRH R ∧
    ∀ s : ℂ, (a = 0 ∨ (s ≠ 0 ∧ s ≠ 1)) → R s = (s * (s - 1)) ^ a * L s

def DedekindERH (completed : ℂ → ℂ) : Prop := ClearedPoles completed 1

def DirichletGRH (completed : ℂ → ℂ) (principal : Bool) : Prop :=
  ClearedPoles completed (if principal then 1 else 0)

def ArtinRH (completed finitePart : ℂ → ℂ) (invariants : ℕ) : Prop :=
  ClearedPoles completed invariants ∧ (invariants = 0 → Differentiable ℂ finitePart)

def EllipticRH (completed : ℂ → ℂ) : Prop :=
  Differentiable ℂ completed ∧ ∀ s : ℂ, completed s = 0 → s.re = 1

def symPole (cm : Bool) (m : ℕ) : ℕ := if cm = true ∧ 4 ∣ m then 1 else 0

def SymmetricRH (arithmetic : ℂ → ℂ) (cm : Bool) (m : ℕ) : Prop :=
  1 ≤ m ∧ ClearedPoles (fun u => arithmetic (u + m / 2)) (symPole cm m)

noncomputable def analyticConductor {d : ℕ} (q : ℝ) (shift : Fin d → ℝ) (t : ℝ) :=
  q * ∏ j, (|t + shift j| + 2)

noncomputable def totalZeros (s : Finset ℝ) (m : ℝ → ℕ) : ℝ := ∑ x ∈ s, (m x : ℝ)

noncomputable def pairEnergy (s : Finset ℝ) (m : ℝ → ℕ) (scale : ℝ) (h : ℝ → ℝ) :=
  ∑ x ∈ s, ∑ y ∈ s, (m x : ℝ) * m y * (4 / (4 + (x - y)^2)) * h (scale * (x - y))

noncomputable def spectralCost (θ κ : ℝ) (r : ℝ → ℝ) :=
  r 0 + 2 * κ * θ ^ 2 * ∫ u in (0 : ℝ)..1, u * r u

noncomputable def profileTransform (θ : ℝ) (r : ℝ → ℝ) (x : ℝ) :=
  θ * (∫ u in (-1 : ℝ)..1,
    (r u : ℂ) * Complex.exp (((2 * Real.pi * θ * x : ℝ) : ℂ) * Complex.I * u)).re

def MontgomeryPairing (s : ℕ → Finset ℝ) (m : ℝ → ℕ) (scale : ℕ → ℝ)
    (θ κ : ℝ) (r : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop,
    |pairEnergy (s n) m (scale n) (profileTransform θ r) -
      spectralCost θ κ r * totalZeros (s n) m| ≤ ε * totalZeros (s n) m

def CountAsymptotic (s : ℕ → Finset ℝ) (m : ℝ → ℕ) (main : ℕ → ℝ) : Prop :=
  Filter.Tendsto (fun n => totalZeros (s n) m / main n) Filter.atTop (nhds 1)

def GuinandWeil (zeroSum arch prime dualPrime pole : (ℝ → ℂ) → ℂ)
    (tests : Set (ℝ → ℂ)) : Prop :=
  ∀ h ∈ tests, zeroSum h = pole h + arch h - (prime h + dualPrime h) / (2 * Real.pi)

def PrimeExplicit (ψ R : ℝ → ℝ) (low high : ℝ → ℝ) (density X h : ℝ) : Prop :=
  ∀ x ∈ Set.Icc X (2 * X), ψ (x + h) - ψ x =
    density * h - low x - high x + R x

def IntervalFormula (w : ℕ → ℝ) (n : ℕ) (main zeros trivial : ℝ) : Prop :=
  ∑ k ∈ Finset.range n, w k = main - zeros - trivial

def CoverageData (small large c : ℝ) (plus minus : ℕ → ℝ) : Prop :=
  (large < c → ∀ᶠ n in Filter.atTop, 1 ≤ plus n) ∧
  (c < small → ∀ᶠ n in Filter.atTop, minus n ≤ 1)

def MixedLimit (plus minus : ℕ → ℝ) (c I : ℝ) : Prop :=
  Filter.Tendsto plus Filter.atTop (nhds (c - I)) ∧
  Filter.Tendsto minus Filter.atTop (nhds (c + I))

end EffectiveZeroSpacingAndShortPrimes
