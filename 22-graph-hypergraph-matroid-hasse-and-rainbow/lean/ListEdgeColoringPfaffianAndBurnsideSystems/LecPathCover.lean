import ListEdgeColoringPfaffianAndBurnsideSystems.LecDelta

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Path


variable {I : Type} {p : ℕ} [Fact p.Prime] {x y : I → ZMod p}

def Valid (x : I → ZMod p) : Prop := Function.Injective (Delta.col 1 x)

theorem Valid.injective (h : Valid x) : Function.Injective x := by
  intro i j h'
  have he : some (i,false) = some (j,false) := h h'
  exact (Prod.mk.inj (Option.some.inj he)).1

theorem Valid.nonzero (h : Valid x) (i : I) : x i ≠ 0 := by
  intro h'
  have he : some (i,false) = none := h h'
  cases he

theorem Valid.separated (h : Valid x) (i j : I) : x i ≠ x j - 1 := by
  intro h'
  have he : some (i,false) = some (j,true) := h h'
  cases he

variable [Fintype I] (e : Option (I × Bool) ≃ Fin p)

include e in
theorem Valid.onto (h : Valid x) : Function.Surjective (Delta.col 1 x) := by
  apply ((Fintype.bijective_iff_injective_and_card _).mpr ⟨h,?_⟩).2
  rw [Fintype.card_congr e, Fintype.card_fin, ZMod.card]

include e in
theorem Valid.successor (h : Valid x) (z : ZMod p) (hz : z ≠ 0) :
    z ∈ Set.range x ↔ z + 1 ∉ Set.range x := by
  constructor
  · rintro ⟨i,rfl⟩ ⟨j,hj⟩
    exact h.separated i j (by rw [hj, add_sub_cancel_right])
  · intro hn
    obtain ⟨u,hu⟩ := h.onto e z
    rcases u with _ | ⟨i,b⟩
    · exact (hz hu.symm).elim
    cases b
    · exact ⟨i,hu⟩
    · exact (hn ⟨i,sub_eq_iff_eq_add.mp hu⟩).elim

include e in
/-- The deleted zero breaks the cycle into a path. Agreement propagates
backwards one unit at a time, so the starting points are forced. -/
theorem Valid.same_range (h : Valid x) (h' : Valid y) : Set.range x = Set.range y := by
  have aux (k : ℕ) : -(k : ZMod p) ∈ Set.range x ↔ -(k : ZMod p) ∈ Set.range y := by
    induction k with
    | zero =>
      simp only [Nat.cast_zero, neg_zero, Set.mem_range]
      exact iff_of_false (fun ⟨i,hi⟩ => h.nonzero i hi) (fun ⟨j,hj⟩ => h'.nonzero j hj)
    | succ k ih =>
      by_cases hz : -((k.succ : ℕ) : ZMod p) = 0
      · rw [hz]
        exact iff_of_false (fun ⟨i,hi⟩ => h.nonzero i hi) (fun ⟨j,hj⟩ => h'.nonzero j hj)
      · rw [h.successor e _ hz, h'.successor e _ hz, Nat.cast_succ,
          show -((k : ZMod p) + 1) + 1 = -(k : ZMod p) by ring, ih]
  ext z
  simpa using aux (-z).val

include e in
theorem Valid.relabel (h : Valid x) (h' : Valid y) :
    ∃ σ : Equiv.Perm I, y = x ∘ σ := by
  have hi (i : I) : ∃ j : I, x j = y i := by
    change y i ∈ Set.range x
    rw [h.same_range e h']
    exact Set.mem_range_self i
  choose f hf using hi
  have hinj : Function.Injective f := fun i j he =>
    h'.injective ((hf i).symm.trans ((congrArg x he).trans (hf j)))
  exact ⟨Equiv.ofBijective _ ⟨hinj, Finite.surjective_of_injective hinj⟩,
    funext fun i => (hf i).symm⟩

end Lec.Path

