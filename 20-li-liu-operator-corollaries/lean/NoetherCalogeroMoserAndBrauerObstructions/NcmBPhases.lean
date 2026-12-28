import NoetherCalogeroMoserAndBrauerObstructions.NcmBCohomology
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable def brauerHalf : BrauerPhase := ↑((1:ℚ)/2)
noncomputable def brauerQuarter : BrauerPhase := ↑((1:ℚ)/4)

theorem brauerHalf_ne_zero : brauerHalf ≠ 0 := by
  have : Fact (0 < (1:ℚ)) := ⟨by norm_num⟩
  have hm : (1:ℚ)/2 ∈ Set.Ico 0 1 := ⟨by norm_num, by norm_num⟩
  unfold brauerHalf
  rw [Ne, AddCircle.coe_eq_zero_iff_of_mem_Ico hm]
  norm_num

theorem brauerHalf_add : brauerHalf + brauerHalf = 0 := by
  unfold brauerHalf
  rw [← AddCircle.coe_add, add_halves, AddCircle.coe_period]

theorem brauerQuarter_add : brauerQuarter + brauerQuarter = brauerHalf := by
  unfold brauerHalf brauerQuarter
  rw [← AddCircle.coe_add]
  norm_num

theorem brauerBit_cases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide +kernel

noncomputable def brauerEmbed : ZMod 2 →+ BrauerPhase where
  toFun z := if z = 0 then 0 else brauerHalf
  map_zero' := by simp
  map_add' a b := by
    have e : (1:ZMod 2) + 1 = 0 := by decide +kernel
    rcases brauerBit_cases a with rfl|rfl <;> rcases brauerBit_cases b with rfl|rfl <;>
      simp [e, brauerHalf_add]

noncomputable def brauerLiftBit (z : ZMod 2) : BrauerPhase :=
  if z = 0 then 0 else brauerQuarter

theorem brauerLiftBit_defect (a b : ZMod 2) :
    brauerEmbed (a*b) = brauerLiftBit a + brauerLiftBit b - brauerLiftBit (a+b) := by
  have e : (1:ZMod 2) + 1 = 0 := by decide +kernel
  rcases brauerBit_cases a with rfl|rfl <;> rcases brauerBit_cases b with rfl|rfl <;>
    simp [brauerEmbed, brauerLiftBit, e, brauerQuarter_add]

end NoetherCalogeroMoserAndBrauerObstructions
