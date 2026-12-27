module

public import StructuralGraphsAndMatroidFlow.ColrCuts

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace StructuralGraphsAndMatroidFlow
open Finset
open scoped Classical

open SimpleGraph
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {v w : V}

lemma open_wedge (h : G.Connected) (hne : G ≠ ⊤) :
    ∃ v a b, G.Adj v a ∧ G.Adj v b ∧ a ≠ b ∧ ¬ G.Adj a b := by
  by_contra! h'
  apply hne
  apply top_unique
  intro a b hab
  have e : insert a (univ.filter (G.Adj a)) = univ := by
    apply solid_univ h _ (subset_univ _) ⟨a, mem_insert_self ..⟩
    intro x hx y _ hxy
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, hxy⟩)
    by_cases hy : y = a
    · exact mem_insert.mpr (.inl hy)
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,
      h' x a y (mem_filter.mp hx).2.symm hxy (Ne.symm hy)⟩)
  have hb : b ∈ insert a (univ.filter (G.Adj a)) := e.symm ▸ mem_univ b
  exact (mem_filter.mp (mem_of_mem_insert_of_ne hb hab.ne.symm)).2

/-- When deleting a vertex exposes a cut, choose neighbors in opposite end parts. -/
lemma end_pair (h2 : ∀ u, Solid G (univ.erase u)) (hw : w ∈ univ.erase v)
    (h : ¬ Solid G ((univ.erase v).erase w)) :
    ∃ a b, G.Adj v a ∧ G.Adj v b ∧ a ≠ b ∧ ¬ G.Adj a b ∧
      Solid G (((univ.erase v).erase a).erase b) := by
  obtain ⟨A, ha, hn, hc, hn'⟩ := split_of_not_solid h
  obtain ⟨C, hca, p, _, hp⟩ := end_part_exists hw ha hn hc
  obtain ⟨D, hdb, q, hq, hq'⟩ := end_part_exists hw sdiff_subset hn' hc.other
  obtain ⟨a, hac, hva⟩ := hp.neighbor h2
  obtain ⟨b, hbd, hvb⟩ := hq'.neighbor h2
  have haa := hca hac
  have hbb := mem_sdiff.mp (hdb hbd)
  have haw := mem_erase.mp (ha haa)
  have haq : a ≠ q := by
    intro he
    subst q
    exact (mem_insert.mp hq).elim haw.1 fun hh => (mem_sdiff.mp hh).2 haa
  have had : a ∉ D := fun hh => (mem_sdiff.mp (hdb hh)).2 haa
  exact ⟨a, b, hva, hvb, fun he => had (he.symm ▸ hbd), fun he => hbb.2 (hc _ haa _ hbb.1 he),
    (hq'.restrict haw.2 haq had).remove (hp.remove (h2 v) hac) hbd⟩

/-- The two neighbors may be precolored alike; the central vertex is held back. -/
theorem brooks_pair [DecidableRel G.Adj] (hd : ∀ x, 3 ≤ G.degree x) (h : G.Connected) (hne : G ≠ ⊤)
    (h2 : ∀ u, Solid G (univ.erase u)) :
    ∃ v a b, G.Adj v a ∧ G.Adj v b ∧ a ≠ b ∧ ¬ G.Adj a b ∧
      Solid G ((univ.erase a).erase b) := by
  by_cases hs : ∀ v w : V, w ∈ univ.erase v → Solid G ((univ.erase v).erase w)
  · obtain ⟨v, a, b, ha, hb, hab, hn⟩ := open_wedge h hne
    have hab' := hs a b (mem_erase.mpr ⟨hab.symm, mem_univ _⟩)
    exact ⟨v, a, b, ha, hb, hab, hn, hab'⟩
  push Not at hs
  obtain ⟨v, w, hw, hw'⟩ := hs
  obtain ⟨a, b, ha, hb, hab, hn, he⟩ := end_pair h2 hw hw'
  refine ⟨v, a, b, ha, hb, hab, hn, ?_⟩
  let S := (univ.erase a).erase b
  have hv : v ∈ S := mem_erase.mpr ⟨hb.ne, mem_erase.mpr ⟨ha.ne, mem_univ _⟩⟩
  have he' : Solid G (S.erase v) := by
    dsimp only [S]
    rw [erase_right_comm, erase_right_comm (a := a)]
    exact he
  have hsz : ({a, b} : Finset V).card < (G.neighborFinset v).card := by
    rw [card_pair hab, card_neighborFinset_eq_degree]
    exact hd v
  obtain ⟨u, hu, hu'⟩ := exists_mem_notMem_of_card_lt_card hsz
  have hvu := (G.mem_neighborFinset v u).mp hu
  have hus : u ∈ S := by simpa [S, and_comm] using hu'
  intro T ht hn hc
  have ht' : (T.erase v).Nonempty := by
    obtain ⟨x, hx⟩ := hn
    by_cases heq : x = v
    · subst x
      exact ⟨u, mem_erase.mpr ⟨hvu.ne.symm, hc v hx u hus hvu⟩⟩
    exact ⟨x, mem_erase.mpr ⟨heq, hx⟩⟩
  have eq := he' _ (erase_subset_erase v ht) ht' (by
    intro x hx y hy hxy
    exact mem_erase.mpr ⟨(mem_erase.mp hy).1,
      hc x (mem_erase.mp hx).2 y (mem_erase.mp hy).2 hxy⟩)
  have hsub : S.erase v ⊆ T := eq ▸ erase_subset v T
  apply Subset.antisymm ht
  intro x hx
  by_cases h' : x = v
  · subst x
    exact hc u (hsub (mem_erase.mpr ⟨hvu.ne.symm, hus⟩)) v hv hvu.symm
  exact hsub (mem_erase.mpr ⟨h', hx⟩)

end StructuralGraphsAndMatroidFlow
