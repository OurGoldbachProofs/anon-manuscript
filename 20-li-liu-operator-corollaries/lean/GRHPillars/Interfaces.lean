module

/- Ported from GRHClassical (Apache-2.0) with new module paths and namespace. -/

/- Adapted from CentralZeroDensity (Apache-2.0). Reworked for the fourth-power estimate. -/

public import GRHPillars.Inputs

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars
noncomputable section
open MeasureTheory Complex
open scoped Classical

def charCoeff {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  χ n * (ArithmeticFunction.vonMangoldt n : ℂ) - (if χ = 1 then 1 else 0)

def charPoly {q : ℕ} (χ : DirichletCharacter ℂ q) (l r : ℕ) (β : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc l r, charCoeff χ n * phase (n * β)

def CharEnergyFour : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ), 8 ≤ X → ∀ (l r q : ℕ) [NeZero q],
    X/4 ≤ l → (r:ℝ) ≤ 2*X → (q:ℝ) ≤ X →
    ∀ (χ : DirichletCharacter ℂ q) (Δ : ℝ), 1/X ≤ Δ → Δ ≤ 1/2 →
      (∫ β in -Δ..Δ, ‖charPoly χ l r β‖^2 +
        ‖deriv (charPoly χ l r) β / (X:ℂ)‖^2) ≤ C * Real.log (3*X)^4 * X * Δ

def synth (c : ℝ) (A : ℝ → ℂ) (x : ℝ) : ℂ :=
  (1 / (2 * Real.pi)) • (∫ t : ℝ, A t * (x : ℂ)^((c : ℂ) + t * I))

def SplitBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (X c T M : ℝ) (A : ℝ → ℂ),
    8 ≤ X → 1/2 < c → c ≤ 1 → X^(2*c) ≤ 100*X → 1 ≤ T → 0 < M →
    Integrable A → (∀ t : ℝ, ‖A t‖ ≤ M / (1+|t|)) →
    ∃ G D : ℝ → ℂ, G = synth c ((Set.Icc (-T) T).indicator A) ∧
      (∀ x : ℝ, 0 < x → HasDerivAt G (D x) x) ∧
      ContinuousOn D (Set.Ioi 0) ∧
      (∫ x in X/8..2*X, ‖D x‖^2) ≤ C * M^2 * T ∧
      (∫ x in X/8..2*X, ‖synth c A x - G x‖^2) ≤ C * M^2 * X^2 / T

def ramp (x h t : ℝ) : ℂ := ((max (x+h-t) 0 : ℝ) - (max (x-t) 0 : ℝ) : ℝ) / (h : ℂ)

def perron (x h : ℝ) (s : ℂ) : ℂ :=
  (((x + h : ℝ) : ℂ) ^ (s + 1) - (x : ℂ) ^ (s + 1)) / ((h : ℂ) * s * (s + 1))

def ShiftBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (c : ℝ), 1/2 < c → c ≤ 3/4 →
    ∃ B : ℝ → ℂ, Continuous B ∧
      (∀ t : ℝ, ‖B t‖ ≤ C * Real.log (2 * (q:ℝ) * (2 + |t|)) * (1 + (c-1/2)⁻¹)) ∧
      ∀ x h : ℝ, 1 ≤ x → 0 < h →
        (∑' n : ℕ, χ n * (ArithmeticFunction.vonMangoldt n : ℂ) * ramp x h n) =
          (if χ = 1 then (1 : ℂ) else 0) * ((x + h/2 : ℝ) : ℂ) +
          (1 / (2 * Real.pi)) • (∫ t : ℝ, B t * perron x h ((c : ℂ) + t * I))

end
end GRHPillars
