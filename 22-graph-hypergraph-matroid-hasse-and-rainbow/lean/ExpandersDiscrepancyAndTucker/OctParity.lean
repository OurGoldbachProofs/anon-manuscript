module
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

/-! The augmented boundary and subdivision with repeated labels removed. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExpandersDiscrepancyAndTucker.Oct
open Finset

variable {α β : Type} [DecidableEq α] [DecidableEq β]

abbrev Co (α : Type) := Finset α → ZMod 2

def delta (f : Co α) : Co α := fun s => ∑ a ∈ s, f (s.erase a)

theorem delta_add (f g : Co α) : delta (f + g) = delta f + delta g := by
  ext1 s
  simp only [delta, Pi.add_apply, sum_add_distrib]

/-- Ordered deletions of two distinct vertices cancel in pairs. -/
theorem delta_sq (f : Co α) (s : Finset α) : delta (delta f) s = 0 := by
  rw [show delta (delta f) s =
      ∑ p ∈ s.sigma (fun a => s.erase a), f ((s.erase p.1).erase p.2) by
    rw [sum_sigma]
    rfl]
  refine sum_involution (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · intro ⟨a, b⟩ _
    exact (show f ((s.erase a).erase b) + f ((s.erase b).erase a) = 0 from by
      rw [erase_right_comm, CharTwo.add_self_eq_zero])
  · intro ⟨a, b⟩ hab _ he
    exact (mem_erase.mp (mem_sigma.mp hab).2).1 (congrArg Sigma.fst he)
  · intro ⟨a, b⟩ hab
    obtain ⟨ha, hb⟩ := mem_sigma.mp hab
    exact mem_sigma.mpr ⟨(mem_erase.mp hb).2, mem_erase.mpr ⟨(mem_erase.mp hb).1.symm, ha⟩⟩
  · intro _ _
    rfl

def cone (a : α) (f : Co α) : Co α :=
  fun s => if a ∈ s then 0 else f (insert a s)

theorem cone_delta (a : α) (f : Co α) : cone a (delta f) = f + delta (cone a f) := by
  ext1 s
  rw [Pi.add_apply]
  by_cases h : a ∈ s
  · have eq : delta (cone a f) s = f s := by
      unfold delta
      rw [sum_eq_single_of_mem a h]
      · simp [cone, insert_erase h]
      · intro b hb hne
        simp [cone, hne.symm, h]
    rw [eq, CharTwo.add_self_eq_zero]
    simp [cone, h]
  · unfold cone delta
    rw [ite_eq_right h, sum_insert h, erase_insert h]
    congr 1
    refine sum_congr rfl fun b hb => ?_
    have hne : a ≠ b := by rintro rfl; contradiction
    simp [erase_insert_of_ne hne, h]

/-- Each deletion lowers the dimension, hence visits maximal flags when k equals the size. -/
noncomputable def flags (L : Finset α → β) : ℕ → Finset α → Co β → ZMod 2
  | 0, _, f => f ∅
  | k + 1, s, f => ∑ a ∈ s, flags L k (s.erase a) (cone (L s) f)

theorem flags_add (L : Finset α → β) (k : ℕ) (s : Finset α) (f g : Co β) :
    flags L k s (f + g) = flags L k s f + flags L k s g := by
  induction k generalizing s f g with
  | zero => rfl
  | succ k ih =>
    have hadd : cone (L s) (f + g) = cone (L s) f + cone (L s) g := by
      ext1 t
      by_cases h : L s ∈ t <;> simp [cone, h]
    simp only [flags, hadd, ih, sum_add_distrib]

theorem flags_zero (L : Finset α → β) (k : ℕ) (s : Finset α) :
    flags L k s 0 = 0 := by
  have h := flags_add L k s 0 0
  rwa [zero_add, CharTwo.add_self_eq_zero] at h

/-- Subdivision and labeling commute with the boundary, including degenerate flags. -/
theorem flags_delta (L : Finset α → β) (k : ℕ) (s : Finset α) (f : Co β) :
    flags L (k + 1) s (delta f) = delta (fun t => flags L k t f) s := by
  induction k generalizing s f with
  | zero =>
    simp only [flags, cone_delta, Pi.add_apply, delta, sum_empty, add_zero]
  | succ k ih =>
    rw [flags, cone_delta]
    simp only [flags_add, ih, sum_add_distrib]
    have h := delta_sq (fun t => flags L k t (cone (L s) f)) s
    unfold delta at h ⊢
    rw [h, add_zero]

end ExpandersDiscrepancyAndTucker.Oct
