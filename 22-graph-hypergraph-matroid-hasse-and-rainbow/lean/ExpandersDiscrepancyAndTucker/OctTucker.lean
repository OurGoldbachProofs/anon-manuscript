module
public import ExpandersDiscrepancyAndTucker.OctHemispheres

/-! A parity proof of the octahedral Tucker lemma. Every chain considered here
consists of nested nonempty signed subsets. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExpandersDiscrepancyAndTucker.Oct
open Finset

variable {α β : Type} [DecidableEq α] [DecidableEq β]

variable (L : Face α → β × Bool)

def Antipodal : Prop := ∀ s, Signed s → s.Nonempty → L (opp s) = twin (L s)

def NoPair : Prop := ∀ s t, Signed t → s.Nonempty → s ⊆ t → L s ≠ twin (L t)

omit [DecidableEq α] in
theorem cone_opp (x : β × Bool) (f : Co (β × Bool)) :
    (fun t => cone (twin x) f (opp t)) = cone x (fun t => f (opp t)) := by
  ext1 t
  simp [cone]

theorem flags_opp (ha : Antipodal L) (k : ℕ) (s : Face α) (hs : Signed s)
    (f : Co (β × Bool)) : flags L k (opp s) f = flags L k s (fun t => f (opp t)) := by
  induction k generalizing s f with
  | zero => simp [flags]
  | succ k ih =>
    rw [flags, flags, opp, sum_map]
    refine sum_congr rfl fun x hx => ?_
    change flags L k ((opp s).erase (twin x)) (cone (L (opp s)) f) = _
    rw [← opp_erase, ha s hs ⟨x, hx⟩, ih _ (hs.mono (erase_subset _ _)), cone_opp]

/-- In a nondegenerate flag, at most one sign of each color occurs. -/
theorem flags_congr (hn : NoPair L) (k : ℕ) (s : Face α) (hs : Signed s)
    (f g : Co (β × Bool))
    (h : ∀ t, Signed t → (∀ y ∈ t, ∃ u, u.Nonempty ∧ u ⊆ s ∧ L u = y) → f t = g t) :
    flags L k s f = flags L k s g := by
  induction k generalizing s f g with
  | zero => exact h ∅ (by simp [Signed]) (by simp)
  | succ k ih =>
    rw [flags, flags]
    refine sum_congr rfl fun x hx => ih _ (hs.mono (erase_subset _ _)) _ _ ?_
    intro t ht H
    by_cases he : L s ∈ t
    · simp [cone, he]
    have hnot : twin (L s) ∉ t := by
      intro hmem
      obtain ⟨u, hu, hus, huL⟩ := H _ hmem
      exact hn u s hs hu (hus.trans (erase_subset _ _)) huL
    simp only [cone, he, ↓reduceIte]
    refine h _ (ht.insert hnot) ?_
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact ⟨s, ⟨x, hx⟩, Subset.rfl, rfl⟩
    · obtain ⟨u, hu, hus, huL⟩ := H _ hy
      exact ⟨u, hu, hus.trans (erase_subset _ _), huL⟩

theorem flags_split (ha : Antipodal L) (hn : NoPair L) (k : ℕ) (s : Face α) (hs : Signed s) :
    flags L (k + 1) s (half (k + 1)) + flags L (k + 1) (opp s) (half (k + 1)) =
      delta (fun t => flags L k t (half k)) s := by
  rw [flags_opp L ha _ _ hs, ← flags_add, ← flags_delta]
  exact flags_congr L hn _ s hs _ _ fun t ht _ => half_split k t ht

/-- The number of labeled flags detected by the top cochain is odd. -/
theorem tucker_parity (ha : Antipodal L) (hn : NoPair L) (l : List α) (hl : l.Nodup) :
    sweep l (fun s => flags L l.length s (half l.length)) ∅ = 1 := by
  induction l with
  | nil => simp [sweep, flags, half]
  | cons x xs ih =>
    obtain ⟨hx, hs⟩ := List.nodup_cons.mp hl
    let a : Face α := {(x, true)}
    let f : Co (α × Bool) := fun s => flags L xs.length s (half xs.length)
    let g : Co (α × Bool) := fun s => flags L (xs.length + 1) s (half (xs.length + 1))
    have ho : opp a = {(x, false)} := by simp [a, opp, swapSign, twin]
    have hf : Fresh xs a := by
      intro y hy b hb
      exact hx ((show y = x from congrArg Prod.fst (mem_singleton.mp hb)) ▸ hy)
    have hsa : Signed a := by
      intro y hy
      rw [mem_singleton.mp hy]
      simp [twin, a]
    change sweep xs g a + sweep xs g {(x, false)} = 1
    rw [← ho, sweep_opp, ← Pi.add_apply, ← sweep_add]
    refine Eq.trans (sweep_congr xs hs _ (delta f) a hf hsa
      (fun s h => flags_split L ha hn xs.length s h)) ?_
    rw [sweep_delta _ hs _ _ hf]
    simpa [delta, a, f] using ih hs

/-- A label consists of its absolute value and its sign. Only labels of nonempty
signed sets count. The values on all other inputs are unrestricted. -/
theorem octahedral_tucker [Fintype α] (C : Finset β) (hC : C.card < Fintype.card α)
    (ha : Antipodal L) (hb : ∀ s, Signed s → s.Nonempty → (L s).1 ∈ C) :
    ∃ s t, Signed t ∧ s.Nonempty ∧ s ⊆ t ∧ L s = twin (L t) := by
  by_contra! hn
  let l : List α := (univ : Finset α).toList
  have hl : l.Nodup := nodup_toList _
  have hp := tucker_parity L ha hn l hl
  have hz : sweep l (fun s => flags L l.length s (half l.length)) ∅ = sweep l 0 ∅ := by
    refine sweep_congr _ hl _ _ _ (Fresh.empty _) (by simp [Signed]) ?_
    intro s hs
    change flags L l.length s _ = 0
    rw [← flags_zero L l.length s]
    apply flags_congr L hn _ s hs
    intro t ht H
    apply half_support
    have hsub : t.image Prod.fst ⊆ C := by
      intro b h
      obtain ⟨y, hy, rfl⟩ := mem_image.mp h
      obtain ⟨u, hu, hus, rfl⟩ := H y hy
      exact hb u (hs.mono hus) hu
    rw [← card_image_of_injOn ht.inj]
    exact lt_of_le_of_lt (card_le_card hsub) (by simpa [l] using hC)
  rw [sweep_zero, Pi.zero_apply, hp] at hz
  exact one_ne_zero hz

/-- Enumerate just the complementary comparable pairs. This finite search
has an executable definition even though the parity proof chooses orientations. -/
def complementaryPairs [Fintype α] : Finset (Face α × Face α) :=
  (univ : Finset (Face α × Face α)).filter fun p =>
    (∀ x ∈ p.2, twin x ∉ p.2) ∧ p.1.Nonempty ∧ p.1 ⊆ p.2 ∧ L p.1 = twin (L p.2)

theorem complementaryPairs_spec [Fintype α] (s t : Face α) :
    (s, t) ∈ complementaryPairs L ↔ Signed t ∧ s.Nonempty ∧ s ⊆ t ∧ L s = twin (L t) := by
  simp [complementaryPairs, Signed]

theorem complementaryPairs_nonempty [Fintype α] (C : Finset β) (hC : C.card < Fintype.card α)
    (ha : Antipodal L) (hb : ∀ s, Signed s → s.Nonempty → (L s).1 ∈ C) :
    (complementaryPairs L).Nonempty := by
  obtain ⟨s, t, h⟩ := octahedral_tucker L C hC ha hb
  exact ⟨(s, t), (complementaryPairs_spec L s t).mpr h⟩

end ExpandersDiscrepancyAndTucker.Oct
