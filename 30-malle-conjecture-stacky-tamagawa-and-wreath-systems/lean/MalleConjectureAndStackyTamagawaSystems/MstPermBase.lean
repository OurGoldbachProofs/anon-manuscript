import MalleConjectureAndStackyTamagawaSystems.MstPermWreath
import MalleConjectureAndStackyTamagawaSystems.MstPermDetection

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {α β : Type*} [Fintype α] [Fintype β]

theorem permIndex_blocks (f : β → Equiv.Perm α) :
    permIndex (blockPerm f 1) = ∑ y, permIndex (f y) := by
  apply Nat.cast_injective (R := ℚ)
  rw [permIndex_sum, Fintype.sum_prod_type, Nat.cast_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [permIndex_sum]
  have he : Function.Semiconj (Prod.mk y) (f y) (blockPerm f 1) := fun _ => rfl
  have hi : Function.Injective (Prod.mk y : α → β × α) :=
    fun _ _ h => congrArg Prod.snd h
  exact Finset.sum_congr rfl fun x _ => congrArg cycleShare (perm_period_embedding he hi x)

theorem permIndex_block_le (f : β → Equiv.Perm α) (y : β) :
    permIndex (f y) ≤ permIndex (blockPerm f 1) := by
  rw [permIndex_blocks]
  exact Finset.single_le_sum (f := fun z => permIndex (f z)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)

variable [DecidableEq β]

/-- A base permutation with a prescribed entry in a single block. -/
def oneBlock (y : β) (g : Equiv.Perm α) : β → Equiv.Perm α :=
  fun z => if z = y then g else 1

omit [Fintype α] [Fintype β] in
theorem oneBlock_self (y : β) (g : Equiv.Perm α) : oneBlock y g y = g := by simp [oneBlock]

omit [Fintype α] [Fintype β] in
theorem oneBlock_other {y z : β} (h : z ≠ y) (g : Equiv.Perm α) :
    oneBlock y g z = 1 := by simp [oneBlock, h]

theorem permIndex_oneBlock (y : β) (g : Equiv.Perm α) :
    permIndex (blockPerm (oneBlock y g) 1) = permIndex g := by
  rw [permIndex_blocks, Finset.sum_eq_single y]
  · rw [oneBlock_self]
  · intro z _ hz
    rw [oneBlock_other hz, permIndex_one]
  · simp

end MalleConjectureAndStackyTamagawaSystems
