import BostonMarkinMinimalRamificationLifting.BmrCentralInvariance
import BostonMarkinMinimalRamificationLifting.BmrJetRelation
import BostonMarkinMinimalRamificationLifting.BmrJetAxis

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

open scoped commutatorElement

open Subgroup

theorem jet_bad_lift : ¬ tame 5 jetX ⁅jetX,jetY⁆ := by
  rw [show (5:ℕ) = 4+1 from rfl, tame_power, jet_fourth]
  exact jet_xxy_ne

theorem jet_good_lift : tame 5 jetX (⁅jetX,jetY⁆⁻¹ * ⁅jetX,jetY⁆) := by
  rw [inv_mul_cancel,show (5:ℕ) = 4+1 from rfl,tame_power,jet_fourth,commutatorElement_one_left]

theorem jet_no_central_repair (z : Jet) (hz : z ∈ center Jet) :
    ¬tame 5 jetX (⁅jetX,jetY⁆ * z) := by
  rw [← defect_one,central_unchanged _ _ _ _ (mem_center_iff.mp hz jetX).symm,defect_one]
  exact jet_bad_lift

theorem jet_residue_central : defect 5 jetX ⁅jetX,jetY⁆ ∈ center Jet := by
  have hx : jetX ^ 5 = jetX := by rw [show (5:ℕ) = 4+1 from rfl,pow_succ,jet_fourth,one_mul]
  rw [defect,hx]
  apply mem_center_iff.mpr
  intro g
  exact (commutatorElement_eq_one_iff_mul_comm.mp (jet_quad jetX jetY jetX g)).symm

end BostonMarkinMinimalRamificationLifting

end
