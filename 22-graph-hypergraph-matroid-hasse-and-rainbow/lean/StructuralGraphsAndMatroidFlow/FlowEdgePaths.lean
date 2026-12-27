module

public import StructuralGraphsAndMatroidFlow.FlowPaths

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace StructuralGraphsAndMatroidFlow

open Set SimpleGraph
namespace Paths
variable {V : Type*} {s t : V}

def incidence (G : SimpleGraph V) (e : Sym2 V) (x : V) : Prop := e ∈ G.edgeSet ∧ x ∈ e

lemma travelReach (G : SimpleGraph V) (T : Set (Sym2 V)) :
    Travel (incidence G) T s t ↔ (G.deleteEdges Tᶜ).Reachable s t := by
  constructor
  · intro p
    induction p with
    | stop => exact .refl _
    | @via x y e _ he hx hy ih =>
      apply ih.trans
      have hedge : e ∈ (G.deleteEdges Tᶜ).edgeSet := by
        rw [edgeSet_deleteEdges]
        exact ⟨hx.1,fun h => h he⟩
      obtain ⟨_,mx⟩ := hx
      obtain ⟨_,my⟩ := hy
      induction e using Sym2.inductionOn with
      | _ a b =>
        rw [mem_edgeSet] at hedge
        rcases Sym2.mem_iff.mp mx with rfl|rfl <;> rcases Sym2.mem_iff.mp my with rfl|rfl
        · exact .refl _
        · exact hedge.reachable
        · exact hedge.symm.reachable
        · exact .refl _
  · rintro ⟨p⟩
    suffices ∀ u v, (G.deleteEdges Tᶜ).Walk u v → Travel (incidence G) T s u →
        Travel (incidence G) T s v from this _ _ p .stop
    intro u v q
    induction q with
    | nil => exact id
    | @cons x y z h _ ih =>
      obtain ⟨a,b⟩ := deleteEdges_adj.mp h
      exact fun r => ih (r.via (e := s(x,y)) (not_not.mp b)
        ⟨a,by simp⟩ ⟨a,by simp⟩)

lemma simpleExtraction (G : SimpleGraph V) {T : Set (Sym2 V)}
    (h : Travel (incidence G) T s t) :
    ∃ p : G.Path s t, ∀ e ∈ p.val.edges, e ∈ T := by
  classical
  obtain ⟨q⟩ := (travelReach G T).mp h
  let r := q.toPath
  have hle : G.deleteEdges Tᶜ ≤ G := deleteEdges_le _
  refine ⟨⟨r.val.mapLe hle, r.isPath.mapLe hle⟩,?_⟩
  intro e he
  change e ∈ (r.val.mapLe hle).edges at he
  rw [SimpleGraph.Walk.edges_mapLe_eq_edges] at he
  have hm := r.val.edges_subset_edgeSet he
  rw [edgeSet_deleteEdges] at hm
  exact not_not.mp hm.2

theorem simpleEdgeMenger [Finite V] (G : SimpleGraph V) (hne : s ≠ t) :
    ∃ D ⊆ G.edgeSet, ¬ (G.deleteEdges D).Reachable s t ∧
      (∀ U, ¬ (G.deleteEdges U).Reachable s t → D.ncard ≤ U.ncard) ∧
      ∃ p : Fin D.ncard → G.Path s t,
        ∀ i j e, e ∈ (p i).val.edges → e ∈ (p j).val.edges → i = j := by
  obtain ⟨D,h,hp⟩ := edgeMenger (incidence G) hne
  have hD : ¬(G.deleteEdges D).Reachable s t := by
    simpa only [EdgeCut,travelReach,compl_compl] using h
  have bound (U) (hu : ¬(G.deleteEdges U).Reachable s t) : D.ncard ≤ U.ncard :=
    edgeBound hne hp (by simpa only [EdgeCut,travelReach,compl_compl] using hu)
  have eq : G.deleteEdges (D ∩ G.edgeSet) = G.deleteEdges D := by
    ext x y
    simp only [deleteEdges_adj,mem_inter_iff,mem_edgeSet]
    tauto
  have sub : D ⊆ G.edgeSet := by
    intro e he
    by_contra hn
    have hlt := ncard_lt_ncard (show D ∩ G.edgeSet ⊂ D from
      ⟨inter_subset_left,fun u => hn (u he).2⟩)
    exact hlt.not_ge (bound _ (by rw [eq]; exact hD))
  obtain ⟨p,hp,d⟩ := hp
  choose q hq using fun i => simpleExtraction G (hp i)
  exact ⟨D,sub,hD,bound,q,fun i j e a b => d _ _ _ (hq i e a) (hq j e b)⟩

end Paths

end StructuralGraphsAndMatroidFlow
