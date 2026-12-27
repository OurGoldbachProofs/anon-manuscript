import ListEdgeColoringPfaffianAndBurnsideSystems.LecPathCover

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Path


variable {I : Type} [Fintype I] {p : ℕ} [Fact p.Prime]

def rank (i : I) : ℕ := (Fintype.equivFin I i).val

def label : Option (I × Bool) → ℕ
  | none => 0
  | some (i,false) => 2 * rank i + 2
  | some (i,true) => 2 * rank i + 1

def evens (i : I) : ZMod p := ↑(2 * rank i + 2 : ℕ)

theorem rank_injective : Function.Injective (rank (I := I)) := by
  intro i j h
  exact (Fintype.equivFin I).injective (Fin.ext h)

theorem label_injective : Function.Injective (label (I := I)) := by
  rintro (_ | ⟨i,b⟩) (_ | ⟨j,c⟩)
  · exact fun _ => rfl
  · cases c <;> simp [label]
  · cases b <;> simp [label]
  cases b <;> cases c <;> simp only [label, Option.some.injEq, Prod.mk.injEq]
  all_goals
    intro h
    first
    | omega
    | exact ⟨rank_injective (by omega),trivial⟩

theorem label_col (u : Option (I × Bool)) :
    Delta.col 1 (evens (p := p)) u = (label u : ZMod p) := by
  rcases u with _ | ⟨i,b⟩
  · simp [Delta.col, label]
  cases b <;> simp [Delta.col, label, evens]
  ring

variable (e : Option (I × Bool) ≃ Fin p)

omit [Fact p.Prime] in
include e in
theorem card_layers : Fintype.card I * 2 + 1 = p := by
  simpa using Fintype.card_congr e

omit [Fact p.Prime] in
include e in
theorem label_lt (u : Option (I × Bool)) : label u < p := by
  have hc := card_layers e
  rcases u with _ | ⟨i,b⟩
  · simp only [label]
    omega
  have hi : rank i < Fintype.card I := (Fintype.equivFin I i).isLt
  cases b <;> simp only [label] <;> omega

include e in
theorem evens_valid : Valid (evens (I := I) (p := p)) := by
  intro u v h
  rw [label_col, label_col] at h
  have he := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (label_lt e u), ZMod.val_natCast_of_lt (label_lt e v)] at he
  exact label_injective he

end Lec.Path

