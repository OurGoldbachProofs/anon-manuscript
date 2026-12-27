module

public import StructuralGraphsAndMatroidFlow.MatrArboricity

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

open Set Matroid
namespace StructuralGraphsAndMatroidFlow
namespace Edmonds
variable {α : Type*} {V : Type*} {I A : Set α} {a b : α → V}

open SimpleGraph

lemma hasEnds (e : Sym2 V) : ∃ p : V × V, s(p.1, p.2) = e :=
  Sym2.inductionOn e fun x y => ⟨(x, y), rfl⟩

noncomputable def firstEnd (e : Sym2 V) : V := (Classical.choose (hasEnds e)).1
noncomputable def lastEnd (e : Sym2 V) : V := (Classical.choose (hasEnds e)).2

lemma endpoints (e : Sym2 V) : s(firstEnd e, lastEnd e) = e := Classical.choose_spec (hasEnds e)

lemma simpleLoopless (G : SimpleGraph V) (e : Sym2 V) (he : e ∈ G.edgeSet) :
    firstEnd e ≠ lastEnd e := by
  have h : s(firstEnd e, lastEnd e) ∈ G.edgeSet := (endpoints e).symm ▸ he
  exact ((G.mem_edgeSet).mp h).ne

variable [Finite V] {G : SimpleGraph V}

lemma acyclicForest (h : G.IsAcyclic) : Forest firstEnd lastEnd G.edgeSet := by
  apply (forest_iff_sparse Subset.rfl (simpleLoopless G)).mpr
  refine ⟨Subset.rfl, ?_⟩
  intro X hx
  rw [inter_eq_self_of_subset_right hx]
  rcases X.eq_empty_or_nonempty with rfl | ⟨e, he⟩
  · simp
  let W := used firstEnd lastEnd X
  let _ : Nonempty W := ⟨firstEnd e, Or.inl ⟨e, he, rfl⟩⟩
  have h1 := (h.induce W).ncard_edgeSet_add_one_le_card
  rw [Nat.card_coe_set_eq] at h1
  have sub : X ⊆ Sym2.map (@Subtype.val _ (· ∈ W)) '' (G.induce W).edgeSet := by
    intro f hf
    let u : W := ⟨firstEnd f, Or.inl ⟨f, hf, rfl⟩⟩
    let v : W := ⟨lastEnd f, Or.inr ⟨f, hf, rfl⟩⟩
    refine ⟨s(u,v), ?_, endpoints f⟩
    rw [edgeSet_induce, mem_preimage, Sym2.map_mk]
    change s(firstEnd f, lastEnd f) ∈ G.edgeSet
    rw [endpoints]
    exact hx hf
  have h2 := (ncard_le_ncard sub).trans ncard_image_le
  change X.ncard ≤ W.ncard - 1
  omega

lemma forestAcyclic (h : Forest firstEnd lastEnd G.edgeSet) : G.IsAcyclic := by
  classical
  intro u p hp
  have h1 := leafCount h _ p.edgeSet_subset_edgeSet
  have h2 : used firstEnd lastEnd p.edgeSet ⊆ (↑p.support.tail.toFinset : Set V) := by
    intro v hv
    obtain ⟨e, he, hve⟩ := incident_nonempty.mpr hv
    have hv' : v ∈ e := by
      have hv'' : v ∈ s(firstEnd e, lastEnd e) := Sym2.mem_iff.mpr (hve.imp Eq.symm Eq.symm)
      rwa [endpoints] at hv''
    have hvs := Walk.mem_support_of_mem_edges (p.mem_edgeSet.mp he) hv'
    rw [Finset.mem_coe, List.mem_toFinset]
    exact (p.mem_support_iff.mp hvs).elim (fun heq => heq.symm ▸ p.end_mem_tail_support hp.not_nil) id
  have h3 := ncard_le_ncard h2
  rw [ncard_coe_finset, List.toFinset_card_of_nodup hp.support_nodup,
    List.length_tail, p.length_support] at h3
  rw [hp.isTrail.ncard_edgeSet, forestLimit] at h1
  have h4 := hp.three_le_length
  omega

theorem simpleForest_iff {X : Set (Sym2 V)} (hx : X ⊆ G.edgeSet) :
    Forest firstEnd lastEnd X ↔ (fromEdgeSet X).IsAcyclic := by
  have h : (fromEdgeSet X).edgeSet = X := by
    rw [edgeSet_fromEdgeSet]
    exact le_antisymm sdiff_subset (fun _ h' => ⟨h', G.edgeSet_subset_compl_diagSet (hx h')⟩)
  constructor
  · intro h'
    apply forestAcyclic
    rwa [h]
  intro h'
  simpa only [h] using acyclicForest h'

theorem nashWilliamsSimple (G : SimpleGraph V) :
    ∃ k, IsLeast {i | ∃ P : Fin i → Set (Sym2 V),
      (∀ j, (fromEdgeSet (P j)).IsAcyclic) ∧
      (∀ j l, j ≠ l → Disjoint (P j) (P l)) ∧ (⋃ j, P j) = G.edgeSet} k ∧
      IsGreatest (densities firstEnd lastEnd G.edgeSet) k := by
  obtain ⟨k, ⟨⟨P, hp, hd, he⟩, hmin⟩, hmax⟩ := nashWilliams (simpleLoopless G)
  refine ⟨k, ⟨⟨P, fun j => (simpleForest_iff ((subset_iUnion P j).trans he.le)).mp
    (hp j), hd, he⟩, ?_⟩, hmax⟩
  rintro i ⟨Q, hq, hd', he'⟩
  exact hmin (show ForestCover firstEnd lastEnd G.edgeSet i from
    ⟨Q, fun j => (simpleForest_iff ((subset_iUnion Q j).trans he'.le)).mpr (hq j), hd', he'⟩)

end Edmonds
end StructuralGraphsAndMatroidFlow

