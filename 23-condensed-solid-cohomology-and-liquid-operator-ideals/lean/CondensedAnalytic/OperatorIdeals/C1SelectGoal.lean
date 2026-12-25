import CondensedAnalytic.LiquidTheory.StripSelection

/-! Scalar interface to the improved strip argument. -/
noncomputable section
namespace CondensedAnalytic.OperatorIdeals.C1
open CondensedAnalytic.LiquidTheory.Price

def improved := K * (1 - 1 / 10^120)
def loss : ℝ := 1 / 10^17
def extra : ℝ := 1 / 10^19
def batch : ℕ := 10^30
def contraction : ℝ := 1 / 10^16

def light (P U : ℝ) := U ≤ P^2 / 10^33
def unitBound (P U x : ℝ) := x*P^2 ≤ 9*U^2

variable {I J : Type} [DecidableEq I] [DecidableEq J]

def uniformCut (u : I → ℝ) (v : J → ℝ) (s : Finset I) (l : Finset J) :=
  ∃ t ⊆ s, t.Nonempty ∧ pay u t * root (mass v l) ≤
    improved * (credit u s - credit u (s \ t)) * credit v l

def groupCost (P U : ℝ) := extra * (potential P)^2 / root U

def compressedCut (u : I → ℝ) (v : J → ℝ) (s : Finset I) (l : Finset J) :=
  light (total u s) (mass u s) ∧ (∀ i ∈ s, unitBound (total u s) (mass u s) (u i)) ∧
  ∃ t ⊆ l, t.Nonempty ∧
    root ((1-loss)*mass u s) * pay v t +
    groupCost (total u s) (mass u s) * root (mass v l) ≤
    improved * credit u s * (credit v l - credit v (l \ t))

def Selection : Prop :=
  ∀ {I J : Type} [DecidableEq I] [DecidableEq J] {u : I → ℝ} {v : J → ℝ}
    {s : Finset I} {l : Finset J}, (∀ i, 0 ≤ u i) → (∀ j, 0 ≤ v j) →
    0 < mass u s → 0 < mass v l →
    uniformCut u v s l ∨ uniformCut v u l s ∨ compressedCut u v s l

end CondensedAnalytic.OperatorIdeals.C1
