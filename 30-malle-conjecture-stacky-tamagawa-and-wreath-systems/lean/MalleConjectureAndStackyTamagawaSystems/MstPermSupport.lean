import MalleConjectureAndStackyTamagawaSystems.MstPermBase

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]

/-- Equality with a single contribution forces every other block to be fixed. -/
theorem permIndex_single_iff (f : β → Equiv.Perm α) (y : β) :
    permIndex (blockPerm f 1) = permIndex (f y) ↔ f = oneBlock y (f y) := by
  constructor
  · intro he
    rw [permIndex_blocks, ← Finset.add_sum_erase _ _ (Finset.mem_univ y),
      add_eq_left] at he
    funext z
    by_cases hz : z = y
    · subst z
      rw [oneBlock_self]
    · rw [oneBlock_other hz, ← permIndex_eq_zero_iff]
      have hz' : z ∈ Finset.univ.erase y := Finset.mem_erase.mpr ⟨hz, Finset.mem_univ _⟩
      have hb := Finset.single_le_sum (f := fun w => permIndex (f w))
        (fun _ _ => Nat.zero_le _) hz'
      exact Nat.eq_zero_of_le_zero (hb.trans_eq he)
  · intro he
    exact (congrArg (fun g => permIndex (blockPerm g 1)) he).trans (permIndex_oneBlock _ _)

omit [Fintype α] [Fintype β] in
theorem oneBlock_mem {A : Subgroup (Equiv.Perm α)} {g : Equiv.Perm α} (hg : g ∈ A)
    (y z : β) : oneBlock y g z ∈ A := by
  by_cases h : z = y
  · subst z
    exact (oneBlock_self y g).symm ▸ hg
  · rw [oneBlock_other h]
    exact A.one_mem

omit [Fintype α] [Fintype β] in
theorem oneBlock_unique {g g' : Equiv.Perm α} {y z : β} (hg : g ≠ 1)
    (he : oneBlock y g = oneBlock z g') : y = z ∧ g = g' := by
  have h := congrFun he y
  rw [oneBlock_self] at h
  by_cases hy : y = z
  · subst z
    rw [oneBlock_self] at h
    exact ⟨rfl, h⟩
  · rw [oneBlock_other hy] at h
    exact (hg h).elim

end MalleConjectureAndStackyTamagawaSystems
