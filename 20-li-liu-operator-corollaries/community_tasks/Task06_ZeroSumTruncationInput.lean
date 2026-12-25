import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-- Index by the target N. The three intermediate matrices remove
low conductors, high ordinates and close pairs in that order. -/
structure TruncationData (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] where
  K : ℕ → ℕ
  atom : ∀ n, Fin (K n) → H →L[ℝ] H
  full : ℕ → H →L[ℝ] H
  high : ℕ → H →L[ℝ] H
  band : ℕ → H →L[ℝ] H
  cut : ℕ → H →L[ℝ] H
  top : ℕ → ℝ
  primeTop : ℕ → ℝ
  S : ℕ → ℝ
  C : ℝ
  A : ℝ

def ZeroSumTruncationInput {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (x : TruncationData H) : Prop :=
  (∀ᶠ n in Filter.atTop, (4 ≤ n ∧ Even n) →
    ‖x.full n - ∑ i, x.atom n i‖ ≤ x.C * (Real.log n)^2 / Real.sqrt n) ∧
  (∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, (4 ≤ n ∧ Even n) →
    ‖x.cut n - x.band n‖ + ‖x.band n - x.high n‖ + ‖x.high n - x.full n‖ ≤
      ε * (Real.log n)^(-x.A)) ∧
  ∀ n, (4 ≤ n ∧ Even n) → |x.top n - x.primeTop n| ≤ ‖x.cut n - ∑ i, x.atom n i‖

section
/- Combine the three discarded ranges and compare the extremal
Rayleigh values by testing at the two maximizing vectors. -/
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (x : TruncationData H)
    (formula : ∀ᶠ n in Filter.atTop, (4 ≤ n ∧ Even n) →
      ‖x.full n - ∑ i, x.atom n i‖ ≤ x.C * (Real.log n)^2 / Real.sqrt n)
    (tails : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, (4 ≤ n ∧ Even n) →
      max ‖x.cut n - x.band n‖ (max ‖x.band n - x.high n‖ ‖x.high n - x.full n‖) ≤
      ε * (Real.log n)^(-x.A))
    (rayleigh : (H →L[ℝ] H) → H → ℝ)
    (lip : ∀ T U v, ‖v‖ = 1 → |rayleigh T v - rayleigh U v| ≤ ‖T - U‖)
    (maxima : ∀ n, (4 ≤ n ∧ Even n) →
      (∃ v, ‖v‖ = 1 ∧ rayleigh (x.cut n) v = x.top n) ∧
      (∃ v, ‖v‖ = 1 ∧ rayleigh (∑ i, x.atom n i) v = x.primeTop n) ∧
      ∀ v, ‖v‖ = 1 → rayleigh (x.cut n) v ≤ x.top n ∧
        rayleigh (∑ i, x.atom n i) v ≤ x.primeTop n)
include formula tails lip maxima

local notation "ZeroSumTruncationInput" => _root_.ZeroSumTruncationInput x

theorem proved_ZeroSumTruncationInput : ZeroSumTruncationInput := by sorry

end
