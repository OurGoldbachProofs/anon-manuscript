import CaccettaHaggkvistFlagAlgebraSystems.ChcCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

variable {V : Type} (A : V → V → Prop) (s : Finset V)

noncomputable def localOut (x : V) : Finset V := by
  classical
  exact s.filter (A x)

noncomputable def missing (x : V) : Finset V := by
  classical
  exact s.filter (fun y => y ≠ x ∧ ¬ A x y ∧ ¬ A y x)

noncomputable def gaps : ℕ := ∑ x ∈ s, (missing A s x).card

variable {A s} {x y : V}

@[simp] theorem mem_localOut : y ∈ localOut A s x ↔ y ∈ s ∧ A x y := by
  classical
  simp [localOut]

@[simp] theorem mem_missing :
    y ∈ missing A s x ↔ y ∈ s ∧ y ≠ x ∧ ¬ A x y ∧ ¬ A y x := by
  classical
  simp [missing]

theorem localOut_subset (A : V → V → Prop) (s : Finset V) (x : V) :
    localOut A s x ⊆ s := fun _ h => (mem_localOut.mp h).1

theorem gaps_mono (A : V → V → Prop) {s t : Finset V} (h : s ⊆ t) :
    gaps A s ≤ gaps A t := by
  unfold gaps
  apply le_trans _ (Finset.sum_le_sum_of_subset h)
  refine Finset.sum_le_sum fun x _ => Finset.card_le_card fun y hy => ?_
  exact mem_missing.mpr ⟨h (mem_missing.mp hy).1, (mem_missing.mp hy).2⟩

end Chc
