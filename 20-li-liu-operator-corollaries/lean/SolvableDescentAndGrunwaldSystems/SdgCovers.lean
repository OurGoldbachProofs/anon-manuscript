import SolvableDescentAndGrunwaldSystems.SdgAlternating
import SolvableDescentAndGrunwaldSystems.SdgQuotient

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

variable {G : Type*} [Group G]

theorem symmetric_obstruction : ¬ Group.IsSolvable (Equiv.Perm (Fin 5)) :=
  subgroup_excludes (alternatingGroup (Fin 5)).subtype
    (alternatingGroup (Fin 5)).subtype_injective aFive_obstruction

theorem any_aFive_cover (π : G →* alternatingGroup (Fin 5))
    (hs : Function.Surjective π) : ¬ Group.IsSolvable G :=
  quotient_excludes π hs aFive_obstruction

theorem abelian_aFour_extension (π : G →* alternatingGroup (Fin 4))
    (hc : ∀ a b : π.ker, a*b = b*a) : Group.IsSolvable G := by
  have := aFour_permitted
  have := Group.isSolvable_of_comm hc
  exact Group.isSolvable_of_ker_le_range π.ker.subtype π
    (fun g hg => ⟨⟨g,hg⟩,rfl⟩)

end SolvableDescentAndGrunwaldSystems
