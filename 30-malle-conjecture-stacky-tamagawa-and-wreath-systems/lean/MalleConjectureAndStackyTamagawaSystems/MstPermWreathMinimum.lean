import MalleConjectureAndStackyTamagawaSystems.MstPermProjection
import MalleConjectureAndStackyTamagawaSystems.MstPermGroup
import MalleConjectureAndStackyTamagawaSystems.MstPermSupport
import MalleConjectureAndStackyTamagawaSystems.MstPermMinimum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
  {A : Subgroup (Equiv.Perm α)} {H : Subgroup (Equiv.Perm β)} {d : ℕ}

/-- A moved block costs at least the full size of one block. -/
theorem IsPermMinimum.lt_moving (hd : IsPermMinimum A d) (f : β → Equiv.Perm α)
    {h : Equiv.Perm β} (hh : h ≠ 1) : d < permIndex (blockPerm f h) :=
  hd.lt_card.trans_le (blockPerm_moved_block f hh)

theorem IsPermMinimum.block_lower (hd : IsPermMinimum A d) {f : β → Equiv.Perm α}
    {h : Equiv.Perm β} (hf : ∀ y, f y ∈ A) (hne : blockPerm f h ≠ 1) :
    d ≤ permIndex (blockPerm f h) := by
  by_cases hh : h = 1
  · subst h
    obtain ⟨y, hy⟩ : ∃ y, f y ≠ 1 := by
      by_contra! hall
      exact hne ((blockPerm_eq_one_iff f 1).mpr ⟨funext hall, rfl⟩)
    exact (hd.lower (f y) (hf y) hy).trans (permIndex_block_le f y)
  · exact (hd.lt_moving f hh).le

theorem IsPermMinimum.wreath [Nonempty β] (hd : IsPermMinimum A d) (H : Subgroup (Equiv.Perm β)) :
    IsPermMinimum (blockGroup A H) d := by
  classical
  constructor
  · obtain ⟨g, hg, hn, he⟩ := hd.attained
    let y := Classical.arbitrary β
    have hidx := (permIndex_oneBlock y g).trans he
    refine ⟨blockPerm (oneBlock y g) 1, blockPerm_mem (oneBlock_mem hg y) H.one_mem,
      (permIndex_pos_iff _).mp ?_, hidx⟩
    exact hidx.symm ▸ hd.pos
  · rintro _ ⟨f, h, hf, _, rfl⟩ hn
    exact hd.block_lower hf hn

theorem IsPermMinimum.wreath_extremal [DecidableEq β] (hd : IsPermMinimum A d)
    (u : Equiv.Perm (β × α)) :
    u ∈ blockGroup A H ∧ permIndex u = d ↔
      ∃ y : β, ∃ g ∈ A, permIndex g = d ∧ u = blockPerm (oneBlock y g) 1 := by
  constructor
  · rintro ⟨⟨f, h, hf, _, rfl⟩, he⟩
    have hh : h = 1 := by
      by_contra hn
      exact (hd.lt_moving f hn).ne he.symm
    subst h
    obtain ⟨y, hy⟩ : ∃ y, f y ≠ 1 := by
      by_contra! hall
      have hone : blockPerm f 1 = 1 := (blockPerm_eq_one_iff f 1).mpr ⟨funext hall, rfl⟩
      rw [hone, permIndex_one] at he
      exact hd.pos.ne he
    have hg := Nat.le_antisymm ((permIndex_block_le f y).trans_eq he)
      (hd.lower (f y) (hf y) hy)
    exact ⟨y, f y, hf y, hg, congrArg (fun v => blockPerm v 1)
      ((permIndex_single_iff f y).mp (he.trans hg.symm))⟩
  · rintro ⟨y, g, hg, he, rfl⟩
    exact ⟨blockPerm_mem (oneBlock_mem hg y) H.one_mem, (permIndex_oneBlock y g).trans he⟩

end MalleConjectureAndStackyTamagawaSystems
