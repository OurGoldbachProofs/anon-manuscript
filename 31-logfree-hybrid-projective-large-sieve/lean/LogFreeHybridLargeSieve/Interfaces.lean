import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Data.Nat.Size
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.LinearCombination
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace LogFreeHybridLargeSieve

def Conductors : Prop := ∀ q a b : ℕ, 0 < q → Nat.Coprime (a*b) q →
      (∑ d ∈ q.divisors,
        if hd : d = 0 then (0 : ℝ) else
          letI : NeZero d := ⟨hd⟩
          letI := Classical.propDecidable
          ∑ χ : DirichletCharacter ℂ d, if χ.IsPrimitive then
            (χ (a : ZMod d) * star (χ (b : ZMod d))).re else 0) =
      if q ∣ (a-b : ℤ).natAbs then (q.totient : ℝ) else 0

structure Inputs : Prop where
  conductors : Conductors
  curvature : ∀ x : ℝ, 0 < x →
      let G := fun s : ℝ => 1/(2*s) - Real.pi/(Real.exp (2*Real.pi*s)-1)
      0 < deriv (deriv G) x ∧
      x^3 * deriv (deriv G) x =
        1 - (Real.pi*x)^3 * Real.cosh (Real.pi*x) / Real.sinh (Real.pi*x)^3
  rounding : ∀ (n : ℕ) (p : ℤ) (u : Fin n → ℤ) (E : Fin n → Fin n → ℤ), 0 < p →
      ∀ x : Fin n → ℝ,
      (∑ i, ∑ j, x i * ((E i j : ℝ) - (↑(u i * u j / p) : ℝ) -
        (if i = j then (n : ℝ) else 0)) * x j) ≤
      ∑ i, ∑ j, x i * ((E i j : ℝ) - (u i : ℝ) * u j / p) * x j
  spacing : ∀ (n A : ℕ) (t : Fin n → ℤ) (a : Fin n → ℕ) (u v : ℝ),
      0 < A → u ≤ v → (∀ i, A ≤ a i ∧ a i < 2*A) →
      (∀ i, u ≤ (t i : ℝ) / a i ∧ (t i : ℝ) / a i ≤ v) →
      Function.Injective (fun i => (t i : ℝ) / a i) →
      (n : ℝ) ≤ 1 + 4 * (A : ℝ)^2 * (v-u)
  balance : ∀ v γ : ℝ, 1 ≤ v →
      let S := Finset.Icc 1 ⌊v⌋₊
      let μ := fun n : ℕ => (ArithmeticFunction.moebius n : ℝ)
      let D := fun s : ℝ => s * ((∑ j ∈ Finset.Icc 1 ⌊s⌋₊, 1 / (j : ℝ)) - Real.log s) - γ * ⌊s⌋₊
      (∑ n ∈ S, μ n / n * Real.log (v / n)) =
        1 - γ / v - (∑ n ∈ S, μ n * D (v / n)) / v

end LogFreeHybridLargeSieve
