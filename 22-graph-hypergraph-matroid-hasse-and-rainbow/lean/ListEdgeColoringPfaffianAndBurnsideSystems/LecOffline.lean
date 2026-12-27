import ListEdgeColoringPfaffianAndBurnsideSystems.LecGame
import Mathlib.Data.Fintype.Card

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec

variable {V C : Type} [DecidableEq V] {G : V → V → Prop} {s : Finset V} {f : V → ℕ}

theorem Win.fromLists (h : Win G s f) (L : V → Finset C)
    (size : ∀ v ∈ s, f v ≤ (L v).card) :
    ∃ c : V → Option C, (∀ v ∈ s, ∃ a ∈ L v, c v = some a) ∧
      ∀ v ∈ s, ∀ w ∈ s, G v w → c v ≠ c w := by
  classical
  induction h generalizing L with
  | @play s f pos reply legal _ ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨v, hv⟩ := hs
      obtain ⟨a, ha⟩ := Finset.card_pos.mp ((pos v hv).trans_le (size v hv))
      let m := s.filter (fun x => a ∈ L x)
      have sub : m ⊆ s := Finset.filter_subset _ _
      have ne : m.Nonempty := ⟨v, Finset.mem_filter.mpr ⟨hv, ha⟩⟩
      have hl := legal m sub ne
      have small (x : V) (hx : x ∈ s \ reply m) :
          debit f m x ≤ ((L x).erase a).card := by
        have hxs := (Finset.mem_sdiff.mp hx).1
        have b := size x hxs
        by_cases he : a ∈ L x
        · simpa only [debit, m, Finset.mem_filter, hxs, he, and_self, ↓reduceIte,
            Finset.card_erase_of_mem he] using Nat.sub_le_sub_right b 1
        simpa [debit, m, he, Finset.erase_eq_of_notMem he] using b
      obtain ⟨c, hc, good⟩ := ih m sub ne (fun x => (L x).erase a) small
      have avoid (x : V) (hx : x ∈ s) (hn : x ∉ reply m) : c x ≠ some a := by
        obtain ⟨b, hb, eq⟩ := hc x (Finset.mem_sdiff.mpr ⟨hx, hn⟩)
        rw [eq]
        exact fun e => (Finset.mem_erase.mp hb).1 (Option.some.inj e)
      refine ⟨fun x => if x ∈ reply m then some a else c x, ?_, ?_⟩
      · intro x hx
        by_cases h : x ∈ reply m
        · exact ⟨a, (Finset.mem_filter.mp (hl.1 h)).2, ite_eq_left h⟩
        obtain ⟨b, hb, eq⟩ := hc x (Finset.mem_sdiff.mpr ⟨hx, h⟩)
        exact ⟨b, (Finset.mem_erase.mp hb).2, (ite_eq_right h).trans eq⟩
      intro x hx y hy hxy
      dsimp only
      split
      next h =>
        split
        next k => exact (hl.2 x h y k hxy).elim
        next k => exact (avoid y hy k).symm
      next h =>
        split
        next _ => exact avoid x hx h
        next k =>
          exact good x (Finset.mem_sdiff.mpr ⟨hx, h⟩) y
            (Finset.mem_sdiff.mpr ⟨hy, k⟩) hxy
    · exact ⟨fun _ => none, fun x hx => (hs ⟨x, hx⟩).elim, fun x hx => (hs ⟨x, hx⟩).elim⟩

variable [Fintype V]

def Choosable (G : V → V → Prop) (f : V → ℕ) : Prop :=
  ∀ {C : Type} (L : V → Finset C), (∀ v, f v ≤ (L v).card) →
    ∃ c : V → C, (∀ v, c v ∈ L v) ∧ ∀ v w, G v w → c v ≠ c w

theorem Paintable.choosable (h : Paintable G f) : Choosable G f := by
  intro C L size
  obtain ⟨c, hc, good⟩ := Win.fromLists h L (fun v _ => size v)
  choose a ha eq using fun v => hc v (Finset.mem_univ v)
  refine ⟨a, ha, fun x y hxy e => good x (Finset.mem_univ x) y (Finset.mem_univ y) hxy ?_⟩
  rw [eq, eq, e]

omit [DecidableEq V] [Fintype V] in
theorem Choosable.color {k : ℕ} (h : Choosable G (fun _ => k)) :
    ∃ c : V → Fin k, ∀ x y, G x y → c x ≠ c y := by
  obtain ⟨c, _, hc⟩ := h (fun _ => (Finset.univ : Finset (Fin k))) (by simp)
  exact ⟨c, hc⟩

theorem Paintable.color {k : ℕ} (h : Paintable G (fun _ => k)) :
    ∃ c : V → Fin k, ∀ x y, G x y → c x ≠ c y :=
  Choosable.color (@Paintable.choosable _ _ _ _ _ h)

end Lec
