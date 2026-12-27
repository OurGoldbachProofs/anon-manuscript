module
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import ExpandersDiscrepancyAndTucker.OctTucker

/-! The two-colorability defect of a hypergraph bounds the chromatic number
of its disjointness graph from below. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExpandersDiscrepancyAndTucker.Oct
open Finset

variable {α β : Type} [DecidableEq α] [DecidableEq β]

def side (s : Face α) (b : Bool) : Finset α :=
  (s.filter fun x => x.2 = b).image Prod.fst

@[simp] theorem mem_side (s : Face α) (b : Bool) (a : α) :
    a ∈ side s b ↔ (a, b) ∈ s := by
  constructor
  · intro h
    obtain ⟨⟨x, y⟩, hxy, hxa⟩ := mem_image.mp h
    obtain ⟨hmem, hyb⟩ := mem_filter.mp hxy
    change x = a at hxa
    change y = b at hyb
    rwa [← hxa, ← hyb]
  · exact fun h => mem_image.mpr ⟨(a,b), mem_filter.mpr ⟨h, rfl⟩, rfl⟩

theorem side_opp (s : Face α) (b : Bool) : side (opp s) (!b) = side s b := by
  ext
  simp [twin]

theorem side_mono {s t : Face α} (h : s ⊆ t) (b : Bool) : side s b ⊆ side t b :=
  fun a ha => (mem_side t b a).mpr (h ((mem_side s b a).mp ha))

theorem sides_disjoint {s : Face α} (h : Signed s) (b : Bool) :
    Disjoint (side s b) (side s (!b)) := by
  rw [disjoint_left]
  intro a ha hb
  exact h (a, b) ((mem_side _ _ _).mp ha) ((mem_side _ _ _).mp hb)

theorem sides_card {s : Face α} (h : Signed s) :
    (side s true).card + (side s false).card = s.card := by
  have he (b : Bool) : (side s b).card = (s.filter fun x => x.2 = b).card :=
    card_image_of_injOn (h.mono (filter_subset _ _)).inj
  rw [he, he]
  simpa using card_filter_add_card_filter_not (s := s) (fun x => x.2 = true)

variable (H : Finset α → Prop)

/-- One vertex for each hyperedge, adjacency iff distinct and disjoint. -/
def disjointness : SimpleGraph {a // H a} where
  Adj u v := u ≠ v ∧ Disjoint u.val v.val
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def Avoids (A : Finset α) : Prop := ∀ E, H E → ¬ E ⊆ A

variable {H} {m d : ℕ} (c : (disjointness H).Coloring (Fin m))

/-- Small faces use their cardinality. Large faces use the color of an edge
contained in the indicated sign class. -/
def Eligible (d : ℕ) (s : Face α) (y : ℕ × Bool) : Prop :=
  (s.card ≤ d ∧ y.1 = s.card - 1) ∨
    ∃ E : {e // H e}, E.val ⊆ side s y.2 ∧ y.1 = d + (c E).val

theorem Eligible.reverse {s : Face α} {y : ℕ × Bool} (h : Eligible c d s y) :
    Eligible c d (opp s) (twin y) := by
  rcases h with hlo | ⟨E, he, hc⟩
  · left
    simpa [opp, twin] using hlo
  · exact .inr ⟨E, by simpa [twin, side_opp] using he, hc⟩

theorem label_exists (hd : ∀ A B, Disjoint A B → Avoids H A → Avoids H B →
    A.card + B.card ≤ d) : ∃ L, Antipodal L ∧ ∀ s, Signed s → Eligible c d s (L s) := by
  classical
  have ex : ∀ s : Face α, ∃ y, Signed s → Eligible c d s y := by
    intro s
    by_cases hs : Signed s
    · by_cases h : s.card ≤ d
      · exact ⟨(s.card - 1, true), fun _ => .inl ⟨h, rfl⟩⟩
      have hw : ∃ b E, H E ∧ E ⊆ side s b := by
        by_contra! hn
        exact h (sides_card hs ▸ hd _ _ (sides_disjoint hs true) (hn true) (hn false))
      obtain ⟨b, E, he, hsub⟩ := hw
      exact ⟨(d + (c ⟨E, he⟩).val, b), fun _ => .inr ⟨⟨E, he⟩, hsub, rfl⟩⟩
    · exact ⟨(0, true), fun h => (hs h).elim⟩
  choose f hf using ex
  let L := fun s => if WellOrderingRel s (opp s) then f s else twin (f (opp s))
  refine ⟨L, ?_, ?_⟩
  · intro s hs hn
    rcases trichotomous_of WellOrderingRel s (opp s) with h | h | h
    · simp [L, h, asymm_of _ h]
    · exact (opp_ne hs hn h.symm).elim
    · simp [L, h, asymm_of _ h]
  · intro s hs
    dsimp [L]
    split
    · exact hf s hs
    · simpa using Eligible.reverse c (hf (opp s) hs.opp_signed)


/-- Dol'nikov's theorem. If at most d vertices can be retained in two
edge-free classes, at least |V| − d colors are necessary. -/
theorem dolnikov [Fintype α] (hne : ∀ E, H E → E.Nonempty)
    (hd : ∀ A B, Disjoint A B → Avoids H A → Avoids H B → A.card + B.card ≤ d) :
    ↑(Fintype.card α - d) ≤ (disjointness H).chromaticNumber := by
  rw [SimpleGraph.le_chromaticNumber_iff_colorable]
  rintro m ⟨c⟩
  by_contra! hlt
  obtain ⟨L, ha, hL⟩ := label_exists c hd
  have hb : ∀ s, Signed s → s.Nonempty → (L s).1 ∈ range (d + m) := by
    intro s hs hn
    rw [mem_range]
    rcases hL s hs with ⟨_, h⟩ | ⟨E, _, h⟩
    · have := card_pos.mpr hn
      omega
    · have := (c E).isLt
      omega
  obtain ⟨s, t, ht, hs, hst, he⟩ :=
    octahedral_tucker L (range (d + m)) (by rw [card_range]; omega) ha hb
  have hf : (L s).1 = (L t).1 := by rw [he]; rfl
  have h₁ := card_pos.mpr hs
  have h₂ := card_le_card hst
  rcases hL s (ht.mono hst) with ⟨_, h⟩ | ⟨E, hE, h⟩ <;>
    rcases hL t ht with ⟨_, h'⟩ | ⟨F, hF, h'⟩
  · have hEq := eq_of_subset_of_card_le hst (by omega)
    subst s
    have hbad : (L t).2 = !(L t).2 := by simpa only [twin] using congrArg Prod.snd he
    cases e : (L t).2 <;> simp [e] at hbad
  · omega
  · omega
  · have sign : (L s).2 = !(L t).2 := by simpa only [twin] using congrArg Prod.snd he
    rw [sign] at hE
    have hdis : Disjoint E.val F.val :=
      (sides_disjoint ht (L t).2).symm.mono (hE.trans (side_mono hst _)) hF
    have hne' : E ≠ F := by
      intro hEF
      subst F
      obtain ⟨x, hx⟩ := hne E.val E.property
      exact disjoint_left.mp hdis hx hx
    exact c.valid (v := E) (w := F) ⟨hne', hdis⟩ (Fin.ext (by omega))

end ExpandersDiscrepancyAndTucker.Oct
