module

public import StructuralGraphsAndMatroidFlow.SpecSimpleTree

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

open Matrix SimpleGraph
namespace StructuralGraphsAndMatroidFlow
namespace Spectral

variable {V : Type*} (G : SimpleGraph V)

def selectedEdges (T : Finset G.edgeSet) : SimpleGraph V :=
  fromEdgeSet (Subtype.val '' (T : Set G.edgeSet))

lemma selectedEdges_eq (T : Finset G.edgeSet) :
    (selectedEdges G T).edgeSet = Subtype.val '' (T : Set G.edgeSet) := by
  rw [selectedEdges, edgeSet_fromEdgeSet]
  refine Set.Subset.antisymm Set.sdiff_subset ?_
  rintro _ ⟨e, he, rfl⟩
  exact ⟨⟨e, he, rfl⟩, fun h => G.not_isDiag_of_mem_edgeSet e.2 (Sym2.mem_diagSet.mp h)⟩

lemma closeWalk {H : SimpleGraph V} (U : Set V)
    (hU : ∀ i j, H.Adj i j → i ∈ U → j ∈ U)
    {x y : V} (w : H.Walk x y) (hx : x ∈ U) : y ∈ U := by
  induction w with
  | nil => exact hx
  | cons ha _ ih => exact ih (hU _ _ ha hx)

lemma selectedConnected [Nonempty V] (T : Finset G.edgeSet) :
    (selectedEdges G T).Connected ↔ joins (firstEnd G) (lastEnd G) T := by
  constructor
  · intro hc U hU x y hx
    obtain ⟨w⟩ := hc x y
    refine closeWalk U ?_ w hx
    intro i j ha
    have hm := ((selectedEdges G T).mem_edgeSet).mpr ha
    rw [selectedEdges_eq] at hm
    obtain ⟨e, he, eq⟩ := hm
    rcases Sym2.eq_iff.mp ((ends G e).trans eq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hU e he).mp
    · exact (hU e he).mpr
  · intro hj
    rw [connected_iff]
    refine ⟨?_, inferInstance⟩
    intro x y
    refine hj {z | (selectedEdges G T).Reachable x z} ?_ x y Reachable.rfl
    intro e he
    have ha : (selectedEdges G T).Adj (firstEnd G e) (lastEnd G e) := by
      rw [← mem_edgeSet, selectedEdges_eq, ends]
      exact ⟨e, he, rfl⟩
    change (selectedEdges G T).Reachable x (firstEnd G e) ↔ (selectedEdges G T).Reachable x (lastEnd G e)
    exact ⟨fun h => h.trans ha.reachable, fun h => h.trans ha.symm.reachable⟩

/-- The edge-set model counts exactly the spanning edge selections satisfying
the usual connected and acyclic predicate. -/
theorem spanningTrees_iff_isTree [Fintype V] [DecidableEq V] [Nonempty V]
    [DecidableRel G.Adj] (T : Finset G.edgeSet) :
    T ∈ spanningTrees G ↔ (selectedEdges G T).IsTree := by
  classical
  rw [spanningTrees, trees, Finset.mem_filter, Finset.mem_powersetCard,
    isTree_iff_connected_and_card, selectedConnected, Nat.card_coe_set_eq,
    selectedEdges_eq, Set.ncard_image_of_injective _ Subtype.val_injective,
    Set.ncard_coe_finset, Nat.card_eq_fintype_card]
  have hp : 0 < Fintype.card V := Fintype.card_pos
  have ht := Finset.subset_univ T
  constructor
  · rintro ⟨⟨_, hn⟩, hc⟩
    exact ⟨hc, by omega⟩
  · rintro ⟨hc, hn⟩
    exact ⟨⟨ht, by omega⟩, hc⟩

end Spectral
end StructuralGraphsAndMatroidFlow
