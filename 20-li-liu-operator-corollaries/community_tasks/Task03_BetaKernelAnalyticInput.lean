import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-- Read the arrays as singular values, in the order original,
difference, shifted and shifted difference. -/
structure BetaData (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  L : ℝ
  S : ℝ
  c : ℝ
  C : ℝ
  U : Fin 4 → H →L[ℂ] H
  σ : Fin 4 → ℕ → ℝ
  density : Fin 4 → H → ℝ → ℂ

def BetaKernelAnalyticInput {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (x : BetaData H) : Prop :=
  (∀ i, IsSelfAdjoint (x.U i) ∧ Summable (x.σ i) ∧
    (∀ j, 0 ≤ x.σ i j ∧ x.σ i j ≤ ‖x.U i‖) ∧
    (∑' j, x.σ i j) ≤ x.C * ![x.L^2, x.L, x.S, x.S] i) ∧
  ‖x.U 0‖ ≤ x.C * x.L ∧
  x.c * x.L^3 ≤ ∑' j, x.σ 0 j ^ 2 ∧
  x.c * x.L ≤ ∑' j, x.σ 1 j ^ 2 ∧
  (∀ i h, x.U i h = 0 → x.density i h = 0) ∧
  ∀ i h, x.density i h = 0 → h = 0

section
/- Sum the pole and regular majorants. Transfer the left block area
and use dense detection of the Fourier density. -/
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (x : BetaData H) (p r : Fin 4 → ℕ → ℝ)
    (regularity : ∀ i, IsSelfAdjoint (x.U i) ∧ Summable (p i) ∧ Summable (r i) ∧
      (∀ j, 0 ≤ x.σ i j ∧ x.σ i j ≤ ‖x.U i‖ ∧ x.σ i j ≤ p i j + r i j) ∧
      (∑' j, p i j) + (∑' j, r i j) ≤ x.C * ![x.L^2, x.L, x.S, x.S] i)
    (pole : ‖x.U 0‖ ≤ x.C * x.L) (hl : 0 < x.L)
    (area : x.c / x.L * (x.L^2)^2 ≤ ∑' j, x.σ 0 j ^ 2)
    (difference : x.c / x.L * x.L^2 ≤ ∑' j, x.σ 1 j ^ 2)
    (support : ∀ i h, x.U i h = 0 → Dense {t | x.density i h t = 0})
    (smooth : ∀ i h, Continuous (x.density i h))
    (total : ∀ i h, x.density i h = 0 → h = 0)
include regularity pole hl area difference support smooth total

local notation "BetaKernelAnalyticInput" => _root_.BetaKernelAnalyticInput x

theorem proved_BetaKernelAnalyticInput : BetaKernelAnalyticInput := by sorry

end
