module

/- Ported from GRHClassical (Apache-2.0) with new module paths and namespace. -/

/- Adapted from CentralZeroDensity (Apache-2.0). Changed namespace and imports. -/

public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars
noncomputable section

def PrimitiveGRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ z : ℂ, 0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2

def phase (x : ℝ) := Complex.exp (2*Real.pi*Complex.I*x)

def centre (q a : ℕ) : ℂ :=
  (∑ b ∈ (Finset.range q).filter (fun b => b.Coprime q),
    phase (a * (b:ℝ) / q)) / (q.totient : ℂ)

/-- The inclusive integer interval is fixed for every numerator. -/
def gridSum (l r q a : ℕ) (β : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc l r, ((ArithmeticFunction.vonMangoldt n : ℂ) *
    phase (n * ((a:ℝ)/q)) - centre q a) * phase (n*β)

def Grid (X C : ℝ) : Prop :=
  ∀ l r q : ℕ, X/4 ≤ l → (r:ℝ) ≤ 2*X → 1 ≤ q → (q:ℝ) ≤ X →
  ∀ Δ : ℝ, 1/X ≤ Δ → Δ ≤ 1/2 →
    ∑ a ∈ Finset.range q, (∫ β in -Δ..Δ,
      ‖gridSum l r q a β‖^2 + ‖deriv (gridSum l r q a) β / (X:ℂ)‖^2) ≤ C*q*X*Δ

def GridTask : Prop :=
  PrimitiveGRH → ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 8 ≤ X → Grid X (C*Real.log (3*X)^8)

end
end GRHPillars
