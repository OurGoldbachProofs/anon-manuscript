import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NonAbelianChebotarevPrimes.TraceInputs

noncomputable def cleared (a : ℕ) (completed : ℂ → ℂ) (s : ℂ) : ℂ :=
  (s * (s-1))^a * completed s

def critical (F : ℂ → ℂ) : Prop :=
  Differentiable ℂ F ∧ F 0 ≠ 0 ∧ F 1 ≠ 0 ∧ ∀ s, F s = 0 → s.re = 1/2

def artinInput (a : ℕ) (finite completed F : ℂ → ℂ) : Prop :=
  critical F ∧ (∀ s, s ≠ 0 → s ≠ 1 → F s = cleared a completed s) ∧
    (a = 0 → Differentiable ℂ finite ∧ Differentiable ℂ completed)

theorem locate (a : ℕ) (finite completed F : ℂ → ℂ)
    (h : artinInput a finite completed F)
    (s : ℂ) (h₀ : s ≠ 0) (h₁ : s ≠ 1) (hs : completed s = 0) : s.re = 1/2 := by
  apply h.1.2.2.2
  rw [h.2.1 s h₀ h₁]
  simp [cleared, hs]

def twistedError (S pole : ℕ → ℂ) (budget : ℕ → ℝ) : Prop :=
  ∀ q, 0 < q → ‖S q - pole q‖ ≤ budget q

theorem errorSum (S pole : ℕ → ℂ) (budget : ℕ → ℝ)
    (h : twistedError S pole budget) (B : ℝ) (Q : ℕ)
    (hb : ∀ j < Q, budget (j+1) ≤ B) :
    ∑ j ∈ Finset.range Q, ‖S (j+1) - pole (j+1)‖ ≤ Q*B := by
  calc
    _ ≤ ∑ _j ∈ Finset.range Q, B :=
      Finset.sum_le_sum (fun j hj => (h (j+1) (Nat.succ_pos j)).trans (hb j (Finset.mem_range.mp hj)))
    _ = _ := by simp

theorem poleFraction (count size degree : ℝ) (h : 0 < size)
    (v : count = size * degree) : count / size = degree := by
  rw [div_eq_iff h.ne', v, mul_comm]

end NonAbelianChebotarevPrimes.TraceInputs
