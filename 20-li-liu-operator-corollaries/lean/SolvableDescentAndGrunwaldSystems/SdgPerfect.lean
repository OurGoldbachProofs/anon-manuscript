import SolvableDescentAndGrunwaldSystems.SdgFiltration

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

variable {G : Type*} [Group G]

theorem persistent_subgroup (H : Subgroup G) (h : H ≤ ⁅H,H⁆)
    (D : ℕ → Subgroup G) (hD : abelianSteps D) (i : ℕ) : H ≤ D i := by
  induction i with
  | zero => exact hD.1.symm ▸ le_top
  | succ i ih => exact h.trans ((Subgroup.commutator_mono ih ih).trans (hD.2 i))

theorem perfect_constant (h : commutator G = ⊤) (D : ℕ → Subgroup G)
    (hD : abelianSteps D) (i : ℕ) : D i = ⊤ :=
  top_unique (persistent_subgroup ⊤ h.ge D hD i)

theorem perfect_nonsolvable [Nontrivial G] (h : commutator G = ⊤) :
    ¬ Group.IsSolvable G := by
  intro hs
  obtain ⟨D,hD,i,hi⟩ := (filtration_iff G).mpr hs
  exact top_ne_bot ((perfect_constant h D hD i).symm.trans hi)

end SolvableDescentAndGrunwaldSystems
