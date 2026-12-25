module

public import GRHApplications.Circle

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApplications
noncomputable section
open GRHPillars Finset

open scoped Classical

def exceptions (l u : ℕ) : Finset ℕ :=
  (Icc l u).filter (fun m => Even m ∧
    ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + q)

def BlockEstimate : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ((exceptions (4*N) (8*N)).card : ℝ) ≤
      C * Real.sqrt N * Real.log (3 * (N:ℝ)) ^ 5

end
end GRHApplications
