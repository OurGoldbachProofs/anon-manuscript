module

public import StructuralGraphsAndMatroidFlow.ColrWalls

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace StructuralGraphsAndMatroidFlow
open Finset
open scoped Classical

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {d : ℕ}

/-- The two-variable color convention is equivalent to coloring the line graph. -/
theorem lineGraph_colorable :
    G.lineGraph.Colorable d ↔ ∃ c, EdgeColors G d c := by
  constructor
  · rintro ⟨f⟩
    let c := fun x y => if h : G.Adj x y then (f ⟨s(x,y), G.mem_edgeSet.mpr h⟩).val else 0
    have he : ∀ x y (h : G.Adj x y), c x y = (f ⟨s(x,y), G.mem_edgeSet.mpr h⟩).val :=
      fun _ _ h => dite_eq_left h
    refine ⟨c, ?_, ?_, ?_⟩
    · intro u v huv
      rw [he _ _ huv, he _ _ huv.symm]
      congr 2
      exact Subtype.ext Sym2.eq_swap
    · intro u v huv
      rw [he _ _ huv]
      exact Fin.isLt _
    intro u v w huv huw hc
    rw [he _ _ huv, he _ _ huw] at hc
    by_contra hne
    apply f.valid _ (Fin.ext hc)
    apply lineGraph_adj_iff_exists.mpr
    refine ⟨?_, u, Sym2.mem_iff.mpr (.inl rfl), Sym2.mem_iff.mpr (.inl rfl)⟩
    intro eq
    rcases Sym2.eq_iff.mp (congrArg Subtype.val eq) with he' | he'
    · exact hne he'.2
    exact huw.ne he'.1
  rintro ⟨c, hc⟩
  have he : ∀ e : G.edgeSet, ∃ x y : V, s(x,y) = e.val := by
    rintro ⟨e, _⟩
    exact Sym2.ind (f := fun e => ∃ x y : V, s(x,y) = e) (fun x y => ⟨x, y, rfl⟩) e
  choose u v huv using he
  have hadj : ∀ e, G.Adj (u e) (v e) := fun e => G.mem_edgeSet.mp (by rw [huv]; exact e.prop)
  let f : G.edgeSet → Fin d := fun e => ⟨c (u e) (v e), hc.2.1 _ _ (hadj e)⟩
  have hf : ∀ (e : G.edgeSet) (x : V), x ∈ e.val →
      ∃ y, G.Adj x y ∧ s(x,y) = e.val ∧ c x y = (f e).val := by
    intro e x hx
    rw [← huv e, Sym2.mem_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨v e, hadj e, huv e, rfl⟩
    exact ⟨u e, (hadj e).symm, Sym2.eq_swap.trans (huv e), hc.1 _ _ (hadj e).symm⟩
  refine ⟨Coloring.mk f ?_⟩
  intro e e' he' eq
  obtain ⟨hne, x, hx, hx'⟩ := lineGraph_adj_iff_exists.mp he'
  obtain ⟨y, hy, hy', hyc⟩ := hf e x hx
  obtain ⟨z, hz, hz', hzc⟩ := hf e' x hx'
  have eq' := hc.2.2 _ _ _ hy hz (hyc.trans ((congrArg Fin.val eq).trans hzc.symm))
  subst z
  exact hne (Subtype.ext (hy'.symm.trans hz'))

theorem vizing_lineGraph [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.lineGraph.chromaticNumber ≤ ↑G.maxDegree + 1 := by
  simpa using (lineGraph_colorable.mpr (vizing G)).chromaticNumber_le

theorem odd_complete_chromaticIndex (k : ℕ) (hk : 1 ≤ k) :
    (⊤ : SimpleGraph (Fin (2*k+1))).lineGraph.chromaticNumber = ↑(2*k : ℕ) + 1 := by
  obtain ⟨_, hu, hl⟩ := odd_complete_wall k hk
  exact chromaticNumber_eq_iff_colorable_not_colorable.mpr
    ⟨lineGraph_colorable.mpr hu, fun h => hl (lineGraph_colorable.mp h)⟩

variable [Fintype V] [DecidableRel G.Adj]

/-- A copy between regular graphs of the same degree and order is induced and onto. -/
lemma regular_copy_iso {W : Type*} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (hg : G.IsRegularOfDegree d) (hh : H.IsRegularOfDegree d)
    (hcard : Fintype.card V = Fintype.card W) (f : G.Copy H) :
    Nonempty (G ≃g H) := by
  have eq : ∀ x, (G.neighborFinset x).image f.toHom = H.neighborFinset (f.toHom x) := by
    intro x
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
      exact (H.mem_neighborFinset ..).mpr (f.toHom.map_adj ((G.mem_neighborFinset ..).mp hz))
    rw [card_image_of_injective _ f.injective, card_neighborFinset_eq_degree,
      card_neighborFinset_eq_degree, hh _, hg _]
  refine ⟨⟨Equiv.ofBijective f.toHom
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨f.injective, hcard⟩), ?_⟩⟩
  intro x y
  change H.Adj (f.toHom x) (f.toHom y) ↔ G.Adj x y
  refine ⟨?_, f.toHom.map_adj⟩
  intro h
  have h' := (H.mem_neighborFinset ..).mpr h
  rw [← eq] at h'
  obtain ⟨z, hz, he⟩ := mem_image.mp h'
  exact f.injective he ▸ (G.mem_neighborFinset ..).mp hz

theorem degree_two_iso_cycle (h : G.Connected) (hr : G.IsRegularOfDegree 2) :
    Nonempty (cycleGraph (Fintype.card V) ≃g G) := by
  obtain ⟨v⟩ := h.nonempty
  have hcy : G.IsCycles := fun {x} _ => by rw [ncard_neighborSet, hr x]
  have hn : (G.neighborSet v).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [ncard_neighborSet, hr v]; decide)
  obtain ⟨p, hp, he⟩ := hcy.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := G.connectedComponentMk v) ((ConnectedComponent.mem_supp_iff ..).mpr rfl) hn
  have ham : p.IsHamiltonianCycle := by
    apply Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr
    refine ⟨hp, fun x => p.mem_verts_toSubgraph.mp ?_⟩
    rw [he, ConnectedComponent.mem_supp_iff]
    exact ConnectedComponent.sound (h x v)
  have hl := (Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mp ham).2
  have hsz : 2 < Fintype.card V := (hr v) ▸ degree_lt_card_verts (G := G) v
  obtain ⟨f⟩ := (cycleGraph_isContained_iff hsz).mpr ⟨v, p, hp, hl⟩
  have hr' : (cycleGraph (Fintype.card V)).IsRegularOfDegree 2 := by
    obtain ⟨n, hn'⟩ := Nat.exists_eq_add_of_le hsz
    rw [hn', Nat.add_comm]
    exact fun _ => cycleGraph_degree_three_le
  exact regular_copy_iso hr' hr (Fintype.card_fin _) f

/-- Brooks with the exception stated by graph isomorphism. -/
theorem brooks_of_not_odd_cycle (h : G.Connected) (hne : G ≠ ⊤)
    (ho : ∀ k : ℕ, 1 ≤ k → ¬Nonempty (cycleGraph (2*k + 1) ≃g G)) :
    G.chromaticNumber ≤ G.maxDegree := by
  apply brooks h hne
  rintro ⟨hr, k, hk⟩
  have h' := degree_two_iso_cycle h hr
  rw [hk] at h'
  obtain ⟨v⟩ := h.nonempty
  have hsz : 2 < Fintype.card V := (hr v) ▸ degree_lt_card_verts (G := G) v
  exact ho k (by omega) h'

end StructuralGraphsAndMatroidFlow
