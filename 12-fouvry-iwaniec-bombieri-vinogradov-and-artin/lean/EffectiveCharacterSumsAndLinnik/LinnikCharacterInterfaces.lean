import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.ExponentialBounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveCharacterSumsAndLinnik

noncomputable def logTest (x : ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * f n * Real.log (x/n)

noncomputable def linearTest (x : ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * f n / n * (1-n/x)

def ZetaWeights : Prop :=
  ∀ s : ℝ, 8 ≤ s →
    s^2 - (s+1)/20 - 2 * Real.log (s^2) - 1 ≤ logTest (s^2) (fun _ => 1) ∧
    Real.log (s^2) - 8/5 ≤ linearTest (s^2) (fun _ => 1)

def TwistedWeights : Prop :=
  ∀ (p : ℕ) [NeZero p] (χ : DirichletCharacter ℂ p), χ.IsPrimitive → χ ≠ 1 →
    ∀ s : ℝ, 8 ≤ s → ∃ B : ℝ, 0 ≤ B ∧
      (1-1/s)^2 * B ≤ Real.log p / 2 - linearTest (s^2) (fun n => (χ n).re) - 13/30 ∧
      logTest (s^2) (fun n => (χ n).re) ≤
        (2+2*s+Real.log (s^2))*B + (Real.log p-1)*Real.log (s^2)/2

noncomputable def primeTest {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  ∑ p ∈ (⌊t^2⌋₊ + 1).primesBelow, χ p * (Real.log p * Real.log (t^2/p) : ℝ)

noncomputable def pole {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ := by
  classical
  exact if χ = 1 then (t:ℂ)^2 else 0

def PrimeSpectrum : Prop :=
  ∀ (q : ℕ) [NeZero q], 1000000 ≤ q → ∀ χ : DirichletCharacter ℂ q,
    let t := 4 * (q.totient : ℝ) * Real.log q
    ∃ (B : ℝ) (Z : ℂ), B ≤ Real.log q ∧ ‖Z‖ ≤ 2*t*B ∧
      ‖primeTest χ t - pole χ t - Z‖ ≤ t * Real.log q

def PsiEstimate (C t₀ : ℝ) : Prop :=
  ∀ t : ℝ, t₀ ≤ t →
    |(∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n) - t| ≤
      C * Real.sqrt t * (Real.log t)^2

noncomputable def apWeight (t : ℝ) (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n * Real.log (t^2/n)

noncomputable def weightedTest {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊t^2⌋₊, χ n * (apWeight t n : ℂ)

noncomputable def secondaryPowers {q : ℕ} (a : ZMod q) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊t^2⌋₊,
    if a = (n : ZMod q) ∧ ¬n.Prime then (apWeight t n : ℂ) else 0

noncomputable def spectralBudget (q : ℕ) (t : ℝ) : ℝ := by
  classical
  exact ∑ χ : DirichletCharacter ℂ q, if χ = 1 then 0 else ‖weightedTest χ t‖

def CosetEstimates : Prop :=
  ∀ (q : ℕ) [NeZero q], 68719476736 ≤ q →
    let L := Real.log q
    let H := (q.totient:ℝ)
    let t := H * L
    128 * L ≤ H ∧
    ‖weightedTest (1 : DirichletCharacter ℂ q) t - (t:ℂ)^2‖ ≤ t ∧
    spectralBudget q t ≤ t * (t-H+2+25*L) ∧
    ∀ a : ZMod q, IsUnit a → ‖secondaryPowers a t‖ ≤ t/2

end EffectiveCharacterSumsAndLinnik
