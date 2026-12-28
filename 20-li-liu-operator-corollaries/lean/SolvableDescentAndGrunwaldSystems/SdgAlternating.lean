import SolvableDescentAndGrunwaldSystems.SdgPerfect
import SolvableDescentAndGrunwaldSystems.SdgSimple
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

theorem alternating_permanent {α : Type*} [Fintype α] [DecidableEq α]
    (h : 5 ≤ Nat.card α) (D : ℕ → Subgroup (alternatingGroup α))
    (hD : abelianSteps D) (i : ℕ) : D i = ⊤ :=
  perfect_constant (commutator_alternatingGroup_eq_top h) D hD i

theorem aFive_obstruction : ¬ Group.IsSolvable (alternatingGroup (Fin 5)) := by
  have h : 5 ≤ Nat.card (Fin 5) := by simp
  have := alternatingGroup.isSimpleGroup h
  exact perfect_nonsolvable (commutator_alternatingGroup_eq_top h)

theorem aFour_permitted : Group.IsSolvable (alternatingGroup (Fin 4)) :=
  alternatingGroup.isSolvable (by simp)

end SolvableDescentAndGrunwaldSystems
