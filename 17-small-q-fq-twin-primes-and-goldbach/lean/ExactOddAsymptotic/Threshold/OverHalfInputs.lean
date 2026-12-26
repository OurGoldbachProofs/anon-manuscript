import Mathlib.Algebra.Polynomial.Div
import ExactOddAsymptotic.Threshold.OverHalfBetti
import ExactOddAsymptotic.Threshold.OverHalfMarks
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExactOddAsymptotic.Threshold.OverHalf
open Polynomial Real
noncomputable section

variable {K : Type} [Field K] [Fintype K]

def Gamma (mob : K[X] → ℤ) (marks : Finset K[X]) (Y : K[X]) : ℝ := by
  classical
  exact ∑ J ∈ marks, if J ∣ Y then (mob (Y /ₘ J) : ℝ) else 0

def APbound (q n m : ℕ) (F : K[X] → ℂ) (C₁ C₂ : ℝ) (g a : K[X])
    (M R : Finset K[X]) : Prop := by
  classical
  exact ‖(∑ Y ∈ M, if g ∣ Y-a then F Y else 0) -
    (↑(R.filter (fun r => IsCoprime r g)).card : ℂ)⁻¹ *
      (∑ Y ∈ M, if IsCoprime Y g then F Y else 0)‖ ≤
    2*(C₁ + C₂ * √(q:ℝ)) * (√(q:ℝ))^(n-m)

def SawinProgressionInput (K : Type) [Field K] [Fintype K] (mob : K[X] → ℤ) : Prop :=
  ∀ (n m d : ℕ), 2 ≤ m → m ≤ n → d ≤ n → ∀ g a : K[X],
    g.Monic → g.natDegree = m → Squarefree g → IsCoprime a g →
    ∀ M R marks : Finset K[X],
    (∀ Y, Y ∈ M ↔ Y.Monic ∧ Y.natDegree = n) →
    (∀ r, r ∈ R ↔ r.degree < (m : WithBot ℕ)) →
    (∀ J, J ∈ marks ↔ J.Monic ∧ J.natDegree = d) →
    APbound (Fintype.card K) n m (fun Y => (Gamma mob marks Y : ℂ))
      (cOne n m d) (cTwo n m d) g a M R

def Shift (n : ℕ) (lam : Kˣ) (h : K[X]) : Prop :=
  h ≠ 0 ∧ (h - C (1-(lam:K)) * X^n).degree < (n : WithBot ℕ)

def UniformSmall (D : ℝ → ℕ → Kˣ → K[X] → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ < κ₀ →
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ lam h, Shift n lam h → |D κ n lam h| ≤ ε

def K4BreachInput (D : Set (ℝ × ℝ) → ℝ → ℕ → Kˣ → K[X] → ℝ) : Prop :=
  Odd (Fintype.card K) → 3 ≤ Fintype.card K →
  ∀ Ω : Set (ℝ × ℝ), IsCompact Ω →
    (∀ z ∈ Ω, triangle z.1 z.2 ∧ breach z.1 z.2) → UniformSmall (D Ω)

def muCost (v : ℝ) : ℝ := 2 * mass v (2-2*v) / v

theorem plain_budget {v : ℝ} (hv : 3/8 ≤ v) (hv' : v ≤ edge) :
    muCost v < log 1058 := by
  have a : 0 < 1-v-3/8 := by unfold edge at hv'; linarith
  have h : muCost v ≤ psi (3/8) v := by
    unfold muCost psi cost
    exact div_le_div_of_nonneg_right
      (by linarith [mass_nonneg (by norm_num : (0:ℝ) < 3/8) a]) (by linarith)
  exact h.trans_lt ((psi_mono (by unfold room; norm_num)
    (by unfold room; norm_num) le_rfl
    (by unfold room; linarith : room ≤ v) (by linarith : 3/8+v < 1)).trans_lt pair_digits)

end
end ExactOddAsymptotic.Threshold.OverHalf
