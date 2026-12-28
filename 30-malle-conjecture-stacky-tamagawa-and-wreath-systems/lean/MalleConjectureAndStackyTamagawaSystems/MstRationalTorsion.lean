import MalleConjectureAndStackyTamagawaSystems.MstBogomolovClass
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

abbrev RationalCircle := AddCircle (1 : ℚ)
def halfTurn : RationalCircle := ((1/2 : ℚ) : RationalCircle)
def quarterTurn : RationalCircle := ((1/4 : ℚ) : RationalCircle)

theorem quarterDouble : quarterTurn + quarterTurn = halfTurn := by
  unfold quarterTurn halfTurn
  rw [← AddCircle.coe_add]
  norm_num

theorem halfDouble : halfTurn + halfTurn = 0 := by
  unfold halfTurn
  rw [← AddCircle.coe_add, show (1:ℚ)/2 + 1/2 = 1 by norm_num]
  exact AddCircle.coe_period _

theorem halfNonzero : halfTurn ≠ 0 := by
  let _ : Fact (0 < (1:ℚ)) := ⟨by norm_num⟩
  unfold halfTurn
  rw [Ne, AddCircle.coe_eq_zero_iff_of_mem_Ico (by constructor <;> norm_num)]
  norm_num

def signEmbedding : ZMod 2 →+ RationalCircle where
  toFun a := if a = 0 then 0 else halfTurn
  map_zero' := by simp
  map_add' := by
    intro a b
    rcases bitCases a with rfl|rfl <;> rcases bitCases b with rfl|rfl <;>
      simp [CharTwo.add_self_eq_zero,halfDouble]

theorem rationalBogomolov :
    bogomolovWitness (liftedCocycle signEmbedding) :=
  nonzeroBogomolov signEmbedding halfNonzero quarterTurn quarterDouble

end MalleConjectureAndStackyTamagawaSystems
