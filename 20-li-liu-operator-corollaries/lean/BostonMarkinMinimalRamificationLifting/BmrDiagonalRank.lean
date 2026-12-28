import BostonMarkinMinimalRamificationLifting.BmrDiagonalMaps
import BostonMarkinMinimalRamificationLifting.BmrGeneration
import BostonMarkinMinimalRamificationLifting.BmrRankComparison

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

theorem model_ranks (c m d : ℕ) :
    Group.rank (model c m d) = d+2 ∧
    Group.rank (Group.Abelianization (model c m d)) = d+2 := by
  let f : model c m d →* Multiplicative (Places d → ZMod 4) :=
    (MonoidHom.fst _ _).comp toMarks
  have h := exact_rank f (fun i => ⟨inertia c m i,rfl⟩)
    (by rw [places_card]; exact model_upper_rank c m d)
  rwa [places_card] at h

end BostonMarkinMinimalRamificationLifting

end
