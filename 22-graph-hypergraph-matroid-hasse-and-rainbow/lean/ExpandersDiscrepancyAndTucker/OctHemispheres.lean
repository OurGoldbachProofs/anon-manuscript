module
public import Mathlib.Tactic.Abel
public import ExpandersDiscrepancyAndTucker.OctSigns

/-! Summing over the signs of free coordinates cancels the internal boundary. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExpandersDiscrepancyAndTucker.Oct
open Finset

variable {α β : Type} [DecidableEq α] [DecidableEq β]

noncomputable def sweep (l : List α) (f : Co (α × Bool)) : Co (α × Bool) := match l with
  | [] => f
  | x :: xs => fun s => sweep xs f (insert (x, true) s) + sweep xs f (insert (x, false) s)

theorem sweep_add (l : List α) (f g : Co (α × Bool)) :
    sweep l (f + g) = sweep l f + sweep l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    ext1 s
    simp only [sweep, ih, Pi.add_apply]
    abel

theorem sweep_zero (l : List α) : sweep l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    ext1 s
    simp [sweep, ih]

theorem sweep_opp (l : List α) (f : Co (α × Bool)) (s : Face α) :
    sweep l f (opp s) = sweep l (fun t => f (opp t)) s := by
  induction l generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [sweep, sweep]
    simp only [← ih, opp_insert, twin, Bool.not_true, Bool.not_false]
    exact add_comm _ _

/-- No coordinate in the list has a sign fixed in advance. -/
def Fresh (l : List α) (s : Face α) : Prop := ∀ x ∈ l, ∀ b, (x, b) ∉ s

omit [DecidableEq α] in
theorem Fresh.empty (l : List α) : Fresh l ∅ := by
  simp [Fresh]

theorem Fresh.step {x : α} {l : List α} {s : Face α} (hf : Fresh (x :: l) s)
    (hn : x ∉ l) (b : Bool) : Fresh l (insert (x, b) s) := by
  intro y hy c h
  rcases mem_insert.mp h with h' | h'
  · exact hn ((show y = x from congrArg Prod.fst h') ▸ hy)
  · exact hf y (.tail _ hy) c h'

theorem sweep_delta (l : List α) (hl : l.Nodup) (f : Co (α × Bool)) (s : Face α)
    (hf : Fresh l s) : sweep l (delta f) s = delta (sweep l f) s := by
  induction l generalizing s with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx, hs⟩ := List.nodup_cons.mp hl
    rw [sweep]
    dsimp only
    rw [ih hs _ (hf.step hx true), ih hs _ (hf.step hx false)]
    have eq (b : Bool) :
        delta (sweep xs f) (insert (x, b) s) =
          sweep xs f s + ∑ y ∈ s, sweep xs f (insert (x, b) (s.erase y)) := by
      have h : (x, b) ∉ s := hf x (.head _) b
      rw [delta, sum_insert h, erase_insert h]
      congr 1
      refine sum_congr rfl fun y hy => ?_
      rw [erase_insert_of_ne (show (x, b) ≠ y by rintro rfl; contradiction)]
    rw [eq, eq, add_add_add_comm, CharTwo.add_self_eq_zero, zero_add]
    rw [delta, sweep]
    simp only [sum_add_distrib]

theorem sweep_congr (l : List α) (hl : l.Nodup) (f g : Co (α × Bool)) (s : Face α)
    (hf : Fresh l s) (hs : Signed s) (h : ∀ t, Signed t → f t = g t) :
    sweep l f s = sweep l g s := by
  induction l generalizing s with
  | nil => exact h _ hs
  | cons x xs ih =>
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp hl
    rw [sweep, sweep]
    exact congrArg₂ (· + ·)
      (ih hn _ (hf.step hx true) (hs.insert (hf x (.head _) false)))
      (ih hn _ (hf.step hx false) (hs.insert (hf x (.head _) true)))

end ExpandersDiscrepancyAndTucker.Oct
