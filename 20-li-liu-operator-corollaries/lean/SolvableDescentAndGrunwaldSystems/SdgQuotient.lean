import SolvableDescentAndGrunwaldSystems.SdgFiltration

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

variable {G H : Type*} [Group G] [Group H]

theorem quotient_excludes (π : G →* H) (hs : Function.Surjective π)
    (hn : ¬ Group.IsSolvable H) : ¬ Group.IsSolvable G :=
  fun _ => hn (Group.isSolvable_of_surjective hs)

theorem subgroup_excludes (ι : G →* H) (hi : Function.Injective ι)
    (hn : ¬ Group.IsSolvable G) : ¬ Group.IsSolvable H :=
  fun _ => hn (Group.isSolvable_of_isSolvable_injective hi)

theorem surviving_image (π : G →* H) (hs : Function.Surjective π)
    (D : ℕ → Subgroup G) (hD : abelianSteps D) (i : ℕ) :
    Subgroup.derivedSeries H i ≤ (D i).map π := by
  rw [← Subgroup.map_derivedSeries_eq hs]
  exact Subgroup.map_mono (derived_lower D hD i)

end SolvableDescentAndGrunwaldSystems
