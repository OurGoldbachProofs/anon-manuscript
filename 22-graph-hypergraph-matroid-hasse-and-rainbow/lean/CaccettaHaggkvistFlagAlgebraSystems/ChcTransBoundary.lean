import CaccettaHaggkvistFlagAlgebraSystems.ChcCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-! Boundary submodularity for the original arc relation.
Only the one-step image includes the reflexive closure. -/

namespace Moser

variable {V : Type} [Fintype V] (A : V → V → Prop)

noncomputable def step (S : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter fun y => y ∈ S ∨ ∃ x ∈ S, A x y

noncomputable def boundary (S : Finset V) : Finset V := by
  classical
  exact step A S \ S

variable {A} {S T : Finset V} {x y : V}

@[simp] theorem mem_step : y ∈ step A S ↔ y ∈ S ∨ ∃ z ∈ S, A z y := by
  classical
  simp [step]

@[simp] theorem mem_boundary : y ∈ boundary A S ↔ y ∉ S ∧ ∃ z ∈ S, A z y := by
  classical
  rw [boundary, Finset.mem_sdiff, mem_step]
  exact ⟨fun h => ⟨h.2, h.1.resolve_left h.2⟩, fun h => ⟨Or.inr h.2, h.1⟩⟩

theorem subset_step : S ⊆ step A S := fun _ h => mem_step.mpr (Or.inl h)

theorem step_mono (h : S ⊆ T) : step A S ⊆ step A T := by
  intro y hy
  rw [mem_step] at hy ⊢
  rcases hy with hy | ⟨z, hz, he⟩
  · exact Or.inl (h hy)
  · exact Or.inr ⟨z, h hz, he⟩

theorem card_step (A : V → V → Prop) (S : Finset V) :
    (step A S).card = S.card + (boundary A S).card := by
  classical
  rw [Nat.add_comm]
  exact (Finset.card_sdiff_add_card_eq_card subset_step).symm

theorem step_union [DecidableEq V] (A : V → V → Prop) (S T : Finset V) :
    step A (S ∪ T) = step A S ∪ step A T := by
  apply Finset.Subset.antisymm
  · intro y hy
    rcases mem_step.mp hy with hy | ⟨z, hz, he⟩
    · exact Finset.union_subset_union subset_step subset_step hy
    · rcases Finset.mem_union.mp hz with h | h
      · exact Finset.mem_union_left _ (mem_step.mpr (Or.inr ⟨z, h, he⟩))
      · exact Finset.mem_union_right _ (mem_step.mpr (Or.inr ⟨z, h, he⟩))
  · exact Finset.union_subset (step_mono Finset.subset_union_left)
      (step_mono Finset.subset_union_right)

theorem boundary_submodular [DecidableEq V] (A : V → V → Prop) (S T : Finset V) :
    (boundary A (S ∪ T)).card + (boundary A (S ∩ T)).card ≤
      (boundary A S).card + (boundary A T).card := by
  have h : step A (S ∩ T) ⊆ step A S ∩ step A T :=
    Finset.subset_inter (step_mono Finset.inter_subset_left) (step_mono Finset.inter_subset_right)
  have hi := Finset.card_le_card h
  have hu := Finset.card_union_add_card_inter (step A S) (step A T)
  rw [← step_union] at hu
  simp only [card_step] at hi hu
  have he := Finset.card_union_add_card_inter S T
  omega

end Moser

end Chc
