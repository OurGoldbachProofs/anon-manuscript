module

/- Ported from GRHClassical (Apache-2.0) with new module paths and namespace. -/

public import GRHPillars.Interfaces

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars
noncomputable section
open Filter
open scoped Topology Classical

noncomputable def progressionMass (q c X : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 X with n % q = c % q, ArithmeticFunction.vonMangoldt n

noncomputable def muMoment (j n : ℕ) : ℝ :=
  (ArithmeticFunction.moebius n : ℝ) * (Real.log n)^j / n

def ShortDivisorAnalyticInput (C σ : ℝ) : Prop :=
  (∀ N q c l u : ℕ, 4 ≤ N → 1 ≤ q → q ≤ N → Nat.Coprime c q → l ≤ u → u ≤ N →
    |progressionMass q c u - progressionMass q c l -
      ((u : ℝ) - l) / Nat.totient q| ≤ C * Real.sqrt N * (Real.log N)^2) ∧
  ∀ j Y : ℕ, j ≤ 1 → 1 ≤ Y →
    ∃ t : ℝ, HasSum (fun n : ℕ => muMoment j (Y+1+n)) t ∧
      |t| ≤ C * (Y : ℝ)^(-σ)

def MomentBound (C σ : ℝ) : Prop :=
  ∀ j Y : ℕ, j ≤ 1 → 1 ≤ Y →
    ∃ t : ℝ, Tendsto (fun K : ℕ => ∑ n ∈ Finset.range K, muMoment j (Y+1+n)) atTop (𝓝 t) ∧
      |t| ≤ C * (Y : ℝ)^(-σ)

def ShortDivisorAnalyticInputTendsto (C σ : ℝ) : Prop :=
  (∀ N q c l u : ℕ, 4 ≤ N → 1 ≤ q → q ≤ N → Nat.Coprime c q → l ≤ u → u ≤ N →
    |progressionMass q c u - progressionMass q c l -
      ((u : ℝ) - l) / Nat.totient q| ≤ C * Real.sqrt N * (Real.log N)^2) ∧ MomentBound C σ

abbrev ShortDivisorAnalyticInputCorrected := ShortDivisorAnalyticInputTendsto

def MertensBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
    |∑ n ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius n : ℝ)| ≤ C * (X : ℝ)^(1/2 + ε)

def CharacterBound (C : ℝ) : Prop :=
  ∀ (N q x : ℕ) [NeZero q], 4 ≤ N → q ≤ N → x ≤ N →
    ∀ χ : DirichletCharacter ℂ q, ‖∑ n ∈ Finset.Icc 1 x, charCoeff χ n‖ ≤
      C * Real.sqrt N * (Real.log (3 * (N:ℝ)))^2

def reciprocal (s : ℂ) : ℂ :=
  (s - 1) / DirichletCharacter.LFunctionTrivChar₁ 1 s

def Littlewood : Prop :=
  ∀ c ε : ℝ, 1/2 < c → c ≤ 3/4 → 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, c ≤ s.re → s.re ≤ 2 →
      ‖reciprocal s‖ ≤ C * (2 + |s.im|)^ε

end
end GRHPillars
