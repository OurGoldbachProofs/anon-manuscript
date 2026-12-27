import ListEdgeColoringPfaffianAndBurnsideSystems.LecNoelGraph

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Noel



variable {s : Finset Vertex} {c : Vertex → Color}

theorem part_tile {v : Vertex} {i : Tile} (h : v ∈ part s (some i)) :
    ∃ b, v = .inr (i,b) := by
  have ht := (Finset.mem_filter.mp h).2
  rcases v with b | ⟨j,b⟩
  · contradiction
  have e : j = i := Option.some.inj ht
  exact ⟨b, by rw [e]⟩

theorem tile_bound (hc : Legal s c) (i : Tile) : (part s (some i)).card ≤ 2 := by
  rw [← list_size (.inr (i, none))]
  apply Finset.card_le_card_of_injOn c
  · intro v hv
    obtain ⟨b, rfl⟩ := part_tile hv
    exact hc.1 _ (Finset.mem_filter.mp hv).1
  intro x hx y hy he
  obtain ⟨a, rfl⟩ := part_tile hx
  obtain ⟨b, rfl⟩ := part_tile hy
  by_cases h : a = b
  · rw [h]
  exact (hc.2 _ (Finset.mem_filter.mp hx).1 _ (Finset.mem_filter.mp hy).1 ⟨rfl, h⟩ he).elim

theorem term_subset (s : Finset Vertex) :
    part s none ⊆ {Sum.inl false, Sum.inl true} := by
  intro v hv
  have ht := (Finset.mem_filter.mp hv).2
  rcases v with b | ⟨i,b⟩
  · cases b <;> simp
  contradiction

theorem blocked (hc : Legal s c) (h₀ : Sum.inl false ∈ s) (h₁ : Sum.inl true ∈ s) :
    ∃ i : Tile, (part s (some i)).card ≤ 1 := by
  have h0 := hc.1 _ h₀
  have h1 := hc.1 _ h₁
  simp only [two, Finset.mem_insert, Finset.mem_singleton] at h0 h1
  obtain ⟨a, ha⟩ : ∃ a, c (.inl false) = (false, a) :=
    h0.elim (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩)
  obtain ⟨b, hb⟩ : ∃ b, c (.inl true) = (true, b) :=
    h1.elim (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩)
  let i : Tile := (a, b)
  refine ⟨i, ?_⟩
  rw [← Finset.card_singleton (Sum.inr (i, none) : Vertex)]
  apply Finset.card_le_card
  intro v hv
  obtain ⟨x, rfl⟩ := part_tile hv
  have hs := (Finset.mem_filter.mp hv).1
  by_cases h : x = none
  · simp [h]
  have hv' := hc.1 _ hs
  simp only [two, Finset.mem_insert, Finset.mem_singleton] at hv'
  rcases hv' with hl | hr
  · exact (hc.2 _ hs _ h₀ h (hl.trans ha.symm)).elim
  exact (hc.2 _ hs _ h₁ h (hr.trans hb.symm)).elim

theorem upper (hc : Legal s c) : s.card ≤ 9 := by
  have h2 : ({Sum.inl false, Sum.inl true} : Finset Vertex).card = 2 :=
    Finset.card_pair (by simp)
  have all (i : Option Tile) : (part s i).card ≤ 2 := by
    cases i with
    | none => exact (Finset.card_le_card (term_subset s)).trans_eq h2
    | some i => exact tile_bound hc i
  by_cases h : (part s none).card ≤ 1
  · exact nine_of_part s none h all
  have eq := Finset.eq_of_subset_of_card_le (term_subset s) (by omega)
  have hs : ({Sum.inl false, Sum.inl true} : Finset Vertex) ⊆ s :=
    eq ▸ (show part s none ⊆ s from Finset.filter_subset _ _)
  obtain ⟨i, hi⟩ := blocked hc (hs (by simp)) (hs (by simp))
  exact nine_of_part s (some i) hi all

theorem lower {k : ℕ} (h : Choosable graph.Adj (fun _ => k)) : 3 ≤ k := by
  by_contra hlt
  obtain ⟨c, hc, hg⟩ := h two (fun v => by change k ≤ _; rw [list_size]; omega)
  have b := upper (s := Finset.univ) (c := c) ⟨fun v _ => hc v, fun x _ y _ => hg x y⟩
  rw [Finset.card_univ, card_vertex] at b
  omega

def keep : Vertex → Bool
  | .inl b => !b
  | .inr (_, u) => u != some true

def nine : Finset Vertex := Finset.univ.filter (fun v => keep v = true)

def exampleColor : Vertex → Color
  | .inl b => (b, false)
  | .inr (i, none) => (false, i.1)
  | .inr (i, some _) => (true, i.2)

theorem nine_card : nine.card = 9 := by decide

theorem attained : Legal nine exampleColor := by
  constructor
  · rintro (b | ⟨i, _ | u⟩) _ <;> simp [exampleColor, two]
  intro v hv w hw h
  have hx : keep v = true := (Finset.mem_filter.mp hv).2
  have hy : keep w = true := (Finset.mem_filter.mp hw).2
  rcases v with a | ⟨i, _ | x⟩ <;> rcases w with b | ⟨j, _ | y⟩ <;>
    simp [keep, adj, exampleColor] at hx hy h ⊢ <;> grind

end Lec.Noel
