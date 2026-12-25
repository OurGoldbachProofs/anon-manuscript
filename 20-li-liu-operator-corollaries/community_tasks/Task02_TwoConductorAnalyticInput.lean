import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-- The two means are evaluated on units. The operators may act on
different Hilbert spaces before restriction. -/
structure ConductorData (H G : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] where
  N : ℕ
  α₂ : ℝ
  α : ℝ
  β : ℝ
  avg : ℕ → ℤ → ℤ → ℝ
  R : G →L[ℂ] H
  T : G →L[ℂ] G
  restricted : H →L[ℂ] H

def TwoConductorAnalyticInput {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (x : ConductorData H G) : Prop :=
  (∀ q ∈ ({x.N, 2*x.N} : Finset ℕ), ∀ n m : ℤ, IsCoprime n (q : ℤ) →
    IsCoprime m (q : ℤ) → x.avg q n m =
      (if (n-m) % (q:ℤ) = 0 then 1 else 0) - (if (n+m) % (q:ℤ) = 0 then 1 else 0)) ∧
  x.restricted = x.R.comp (x.T.comp (ContinuousLinearMap.adjoint x.R)) ∧
  ∀ B : ℝ, (∀ t : ℝ, (Real.exp (2*x.α*t) + Real.exp (2*x.β*t)) /
    (Real.exp (2*x.α₂*t) + Real.exp (2*x.β*t)) ≤ B) → ‖x.R‖^2 ≤ B

section
/- Project the full mean onto odd characters. Extend the pairing
identity to operator equality and transfer the Fourier weight bound. -/
variable {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (x : ConductorData H G) (allMean : ℕ → ℤ → ℝ)
    (orth : ∀ q ∈ ({x.N, 2*x.N} : Finset ℕ), ∀ t : ℤ,
      allMean q t = if t % (q : ℤ) = 0 then 1 else 0)
    (odd : ∀ q ∈ ({x.N, 2*x.N} : Finset ℕ), ∀ n m : ℤ, IsCoprime n (q : ℤ) →
      IsCoprime m (q : ℤ) → x.avg q n m = allMean q (n-m) - allMean q (n+m))
    (pairing : ∀ v w, inner ℂ (x.restricted v) w =
      inner ℂ (x.T (ContinuousLinearMap.adjoint x.R v)) (ContinuousLinearMap.adjoint x.R w))
    (plancherel : ∀ B : ℝ, (∀ t : ℝ, Real.exp (2*x.α*t) + Real.exp (2*x.β*t) ≤
      B * (Real.exp (2*x.α₂*t) + Real.exp (2*x.β*t))) → ‖x.R‖^2 ≤ B)
include orth odd pairing plancherel

local notation "TwoConductorAnalyticInput" => _root_.TwoConductorAnalyticInput x

theorem proved_TwoConductorAnalyticInput : TwoConductorAnalyticInput := by sorry

end
