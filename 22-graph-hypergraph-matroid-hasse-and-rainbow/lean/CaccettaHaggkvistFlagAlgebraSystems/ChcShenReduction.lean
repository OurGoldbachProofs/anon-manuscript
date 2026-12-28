import CaccettaHaggkvistFlagAlgebraSystems.ChcLocal
import Mathlib.Basic.Real.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-! Minimal induced subgraphs and exact outdegree trimming.
The coefficient c is a real variable throughout the finite argument. -/

namespace Shen

variable {V : Type} (A : V → V → Prop) (s : Finset V) (c : ℝ)

def Reaches : Prop := ∀ x ∈ s, c * s.card ≤ ((localOut A s x).card : ℝ)

def ThinBelow : Prop :=
  ∀ t ⊂ s, t.Nonempty → ∃ x ∈ t, ((localOut A t x).card : ℝ) < c * t.card

def Uniform (d : ℕ) : Prop := ∀ x ∈ s, (localOut A s x).card = d

variable {A s c}

theorem smallest (hs : s.Nonempty) (hd : Reaches A s c) :
    ∃ t ⊆ s, t.Nonempty ∧ Reaches A t c ∧ ThinBelow A t c := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : ThinBelow A s c
    · exact ⟨s, Finset.Subset.refl _, hs, hd, h⟩
    unfold ThinBelow at h
    push Not at h
    obtain ⟨t, ht, hn, hd'⟩ := h
    obtain ⟨u, hu, hrest⟩ := ih t ht hn hd'
    exact ⟨u, Finset.Subset.trans hu ht.1, hrest⟩

theorem trim {d : ℕ} (h : ∀ x ∈ s, d ≤ (localOut A s x).card) :
    ∃ B : V → V → Prop, (∀ x y, B x y → A x y) ∧ Uniform B s d := by
  classical
  have hh (x : V) : ∃ t ⊆ localOut A s x, x ∈ s → t.card = d := by
    by_cases hx : x ∈ s
    · obtain ⟨t, ht, he⟩ := Finset.exists_subset_card_eq (h x hx)
      exact ⟨t, ht, fun _ => he⟩
    · exact ⟨∅, Finset.empty_subset _, fun h' => (hx h').elim⟩
  choose F hF hm using hh
  refine ⟨fun x y => y ∈ F x, fun x y he => (mem_localOut.mp (hF x he)).2, ?_⟩
  intro x hx
  have he : localOut (fun x y => y ∈ F x) s x = F x := by
    ext y
    rw [mem_localOut]
    exact ⟨And.right, fun hy => ⟨(mem_localOut.mp (hF x hy)).1, hy⟩⟩
  rw [he, hm x hx]

theorem ThinBelow.subgraph {B : V → V → Prop} (h : ThinBelow A s c)
    (hb : ∀ x y, B x y → A x y) : ThinBelow B s c := by
  intro t ht hn
  obtain ⟨x, hx, hd⟩ := h t ht hn
  refine ⟨x, hx, lt_of_le_of_lt (Nat.cast_le.mpr (Finset.card_le_card ?_)) hd⟩
  intro y hy
  obtain ⟨h', he⟩ := mem_localOut.mp hy
  exact mem_localOut.mpr ⟨h', hb x y he⟩

theorem reduce (ho : Oriented A) (ht : ¬ Triangle A) (hs : s.Nonempty) (hd : Reaches A s c) :
    ∃ (t : Finset V) (B : V → V → Prop) (d : ℕ),
      t ⊆ s ∧ (∀ x y, B x y → A x y) ∧ t.Nonempty ∧ Oriented B ∧ ¬ Triangle B ∧
      c * t.card ≤ (d : ℝ) ∧ Uniform B t d ∧ ThinBelow B t c := by
  obtain ⟨t, hts, hn, hr, hthin⟩ := smallest hs hd
  obtain ⟨v, hv, hm⟩ := Finset.exists_min_image t (fun x => (localOut A t x).card) hn
  obtain ⟨B, hb, hu⟩ := trim hm
  refine ⟨t, B, _, hts, hb, hn, ?_, ?_, hr v hv, hu, hthin.subgraph hb⟩
  · exact fun x y hxy hyx => ho (hb x y hxy) (hb y x hyx)
  · rintro ⟨x, y, z, hxy, hyz, hzx⟩
    exact ht ⟨x, y, z, hb x y hxy, hb y z hyz, hb z x hzx⟩

end Shen

end Chc
