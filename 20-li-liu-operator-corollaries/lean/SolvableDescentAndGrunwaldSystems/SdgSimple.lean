import SolvableDescentAndGrunwaldSystems.SdgFiltration

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

variable {G : Type*} [Group G] [IsSimpleGroup G]

theorem simple_obstruction {a b : G} (hn : a*b ≠ b*a) :
    ¬ ∃ D : ℕ → Subgroup G, abelianSteps D ∧ ∃ i, D i = ⊥ :=
  fun he => hn ((IsSimpleGroup.comm_iff_isSolvable.mpr ((filtration_iff G).mp he)) a b)

theorem simple_perfect {a b : G} (hn : a*b ≠ b*a) : commutator G = ⊤ := by
  rcases (inferInstance : (commutator G).Normal).eq_bot_or_eq_top with he|he
  · exact (simple_obstruction hn ⟨Subgroup.derivedSeries G,
      ⟨rfl,fun _ => le_rfl⟩,1,he⟩).elim
  · exact he

end SolvableDescentAndGrunwaldSystems
