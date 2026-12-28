import BostonMarkinMinimalRamificationLifting.BmrDiagonalMaps
import BostonMarkinMinimalRamificationLifting.BmrDiagonalSize
import BostonMarkinMinimalRamificationLifting.BmrJetClass
import BostonMarkinMinimalRamificationLifting.BmrAffineDepth
import BostonMarkinMinimalRamificationLifting.BmrAffineWitness
import BostonMarkinMinimalRamificationLifting.BmrProjectionDepth

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

theorem model_kill (c m d : ℕ) (hc : 3 ≤ c) :
    (⊤ : Subgroup (model c m d)).lowerCentralSeries c = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  apply Subgroup.mem_bot.mpr
  apply diagonal_ext
  · exact kill_projection toJet hc jet_nil hg
  · exact kill_projection toRotor le_rfl (rotor_nil c) hg
  · exact kill_projection toMarks (show 1 ≤ c by omega) (comm_depth _) hg

theorem model_class (c m d : ℕ) (hc : 3 ≤ c) :
    Group.nilpotencyClass (model c m d) = c := by
  have := (model_two c m d).isNilpotent
  apply le_antisymm
  · exact Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp (model_kill c m d hc)
  · exact lower_via_rotor toRotor (inertia c m none) (inertia c m (some none)) rfl rfl

end BostonMarkinMinimalRamificationLifting

end
