import BostonMarkinMinimalRamificationLifting.BmrJetSize
import BostonMarkinMinimalRamificationLifting.BmrJetAxis

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

theorem jet_nil : (⊤ : Subgroup Jet).lowerCentralSeries 3 = ⊥ := by
  rw [Subgroup.lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top, eq_top_iff]
  intro a _
  exact fun b d e => Subgroup.mem_bot.mpr (jet_quad a b d e)

theorem jet_class : Group.nilpotencyClass Jet = 3 := by
  have := jet_two.isNilpotent
  have h := Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp jet_nil
  have hn : ¬ Group.nilpotencyClass Jet ≤ 2 := by
    intro h₂
    have ht := Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr h₂
    rw [Subgroup.lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top] at ht
    have hx : jetX ∈ Subgroup.upperCentralSeries Jet 2 := by rw [ht]; exact Subgroup.mem_top _
    exact jet_xxy_ne (Subgroup.mem_bot.mp
      (Subgroup.mem_upperCentralSeries_succ_iff.mp
        (Subgroup.mem_upperCentralSeries_succ_iff.mp hx jetY) jetX))
  omega

end BostonMarkinMinimalRamificationLifting

end
