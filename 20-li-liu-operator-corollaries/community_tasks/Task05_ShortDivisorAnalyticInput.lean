import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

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

section
/- Use GRH at the two endpoints. Pass a uniform RH estimate on
finite Möbius tails to the ordinary convergent series. -/
variable (C σ : ℝ)
    (grh : ∀ N q c X : ℕ, 4 ≤ N → 1 ≤ q → q ≤ N → Nat.Coprime c q → X ≤ N →
      |progressionMass q c X - (X : ℝ) / Nat.totient q| ≤
        C * Real.sqrt N * (Real.log N)^2 / 2)
    (rh : ∀ j Y : ℕ, j ≤ 1 → 1 ≤ Y →
      Summable (fun n : ℕ => muMoment j (Y+1+n)) ∧
      ∀ k : ℕ, |∑ n ∈ Finset.range k, muMoment j (Y+1+n)| ≤ C * (Y : ℝ)^(-σ))
include grh rh

local notation "ShortDivisorAnalyticInput" => _root_.ShortDivisorAnalyticInput C σ

theorem proved_ShortDivisorAnalyticInput : ShortDivisorAnalyticInput := by sorry

end
