import Mathlib.GroupTheory.Solvable

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

/-! Each commutator must disappear in the next quotient. Normality is unnecessary here. -/
variable {G : Type*} [Group G]

def abelianSteps (D : ℕ → Subgroup G) : Prop :=
  D 0 = ⊤ ∧ ∀ i, ⁅D i,D i⁆ ≤ D (i+1)

theorem derived_lower (D : ℕ → Subgroup G) (h : abelianSteps D) (i : ℕ) :
    Subgroup.derivedSeries G i ≤ D i := by
  induction i with
  | zero => rw [Subgroup.derivedSeries_zero,h.1]
  | succ i ih =>
    rw [Subgroup.derivedSeries_succ]
    exact (Subgroup.commutator_mono ih ih).trans (h.2 i)

theorem filtration_iff (G : Type*) [Group G] :
    (∃ D : ℕ → Subgroup G, abelianSteps D ∧ ∃ i, D i = ⊥) ↔ Group.IsSolvable G := by
  constructor
  · rintro ⟨D,h,i,hi⟩
    exact ⟨i,le_bot_iff.mp ((derived_lower D h i).trans hi.le)⟩
  · intro h
    exact ⟨Subgroup.derivedSeries G,⟨rfl,fun _ => le_rfl⟩,h.solvable⟩

end SolvableDescentAndGrunwaldSystems
