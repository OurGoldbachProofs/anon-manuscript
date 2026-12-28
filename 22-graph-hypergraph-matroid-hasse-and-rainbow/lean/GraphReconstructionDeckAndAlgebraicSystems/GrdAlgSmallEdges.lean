import GraphReconstructionDeckAndAlgebraicSystems.GrdEdgeDeck

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V]

theorem algOrbitConstant [DecidableEq V] (S R : EdgeFamily V) (h : ∀ e ∈ S,
    ∃ p : Equiv.Perm V, edgeMove p (S.erase e) = R) :
    edgePile S = Multiset.replicate S.card (edgeOrbit R) := by
  rw [edgePile, show S.card = S.val.card from rfl, ← Multiset.map_const' S.val]
  refine Multiset.map_congr rfl ?_
  intro e he
  exact (edgeOrbit_eq _ _).mpr (h _ he)

theorem algFromFamily (S : EdgeFamily V) (h : ∀ x : V, s(x,x) ∉ S) :
    edgeFamily (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))) = S := by
  ext e
  induction e using Sym2.ind with
  | _ i j =>
    rw [edgeFamily_adj, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
    exact and_iff_left_of_imp fun he hi => h j (hi ▸ he)

theorem algEdgeWall [DecidableEq V] (S T R : EdgeFamily V) (hs : ∀ x : V, s(x,x) ∉ S)
    (ht : ∀ x : V, s(x,x) ∉ T) (hc : S.card = T.card)
    (hd : ∀ e ∈ S, ∃ p : Equiv.Perm V, edgeMove p (S.erase e) = R)
    (he : ∀ e ∈ T, ∃ p : Equiv.Perm V, edgeMove p (T.erase e) = R)
    (ha : ∀ x : V, ∃ y, s(x,y) ∈ S) (hb : ∃ z : V, ∀ y, s(z,y) ∉ T) :
    SameEDeck (SimpleGraph.fromEdgeSet (S : Set (Sym2 V)))
      (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))) ∧
    ¬ Nonempty (SimpleGraph.fromEdgeSet (S : Set (Sym2 V)) ≃g
      SimpleGraph.fromEdgeSet (T : Set (Sym2 V))) := by
  constructor
  · unfold SameEDeck eDeck
    rw [algFromFamily S hs, algFromFamily T ht, algOrbitConstant S R hd,
      algOrbitConstant T R he, hc]
  rw [edgeFamily_iso_iff, algFromFamily S hs, algFromFamily T ht]
  rintro ⟨p,hp⟩
  obtain ⟨z,hz⟩ := hb
  obtain ⟨x,rfl⟩ := p.surjective z
  obtain ⟨y,hy⟩ := ha x
  apply hz (p y)
  rw [← hp]
  exact (edgeMove_mem p S s(x,y)).mpr hy

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

def algDouble : EdgeFamily (Fin 4) := {s(0,1),s(2,3)}

def algWedge : EdgeFamily (Fin 4) := {s(0,1),s(0,2)}

def algDoubleGraph : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet algDouble

def algWedgeGraph : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet algWedge

theorem algDoubleDeletes : ∀ e ∈ algDouble, ∃ p : Equiv.Perm (Fin 4),
    edgeMove p (algDouble.erase e) = {s(0,1)} := by
  intro e he
  simp only [algDouble, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl
  · exact ⟨(Equiv.swap 0 2).trans (Equiv.swap 1 3), by decide⟩
  · exact ⟨Equiv.refl _, by decide⟩

theorem algWedgeDeletes : ∀ e ∈ algWedge, ∃ p : Equiv.Perm (Fin 4),
    edgeMove p (algWedge.erase e) = {s(0,1)} := by
  intro e he
  simp only [algWedge, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl
  · exact ⟨Equiv.swap 1 2, by decide⟩
  · exact ⟨Equiv.refl _, by decide⟩

theorem algTwoEdgeWall :
    (edgeFamily algDoubleGraph).card = 2 ∧ (edgeFamily algWedgeGraph).card = 2 ∧
    SameEDeck algDoubleGraph algWedgeGraph ∧ ¬ Nonempty (algDoubleGraph ≃g algWedgeGraph) := by
  have hs : ∀ x, s(x,x) ∉ algDouble := by decide
  have ht : ∀ x, s(x,x) ∉ algWedge := by decide
  refine ⟨?_, ?_, algEdgeWall algDouble algWedge _ hs ht (by decide)
    algDoubleDeletes algWedgeDeletes (by decide) (by decide)⟩
  · rw [algDoubleGraph, algFromFamily _ hs]
    decide
  · rw [algWedgeGraph, algFromFamily _ ht]
    decide

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

def algClaw : EdgeFamily (Fin 4) := {s(0,1),s(0,2),s(0,3)}

def algTriangle : EdgeFamily (Fin 4) := {s(0,1),s(0,2),s(1,2)}

def algClawGraph : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet algClaw

def algTriangleGraph : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet algTriangle

theorem algClawDeletes : ∀ e ∈ algClaw, ∃ p : Equiv.Perm (Fin 4),
    edgeMove p (algClaw.erase e) = algWedge := by
  intro e he
  simp only [algClaw, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact ⟨Equiv.swap 1 3, by decide⟩
  · exact ⟨Equiv.swap 2 3, by decide⟩
  · exact ⟨Equiv.refl _, by decide⟩

theorem algTriangleDeletes : ∀ e ∈ algTriangle, ∃ p : Equiv.Perm (Fin 4),
    edgeMove p (algTriangle.erase e) = algWedge := by
  intro e he
  simp only [algTriangle, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact ⟨Equiv.swap 0 2, by decide⟩
  · exact ⟨Equiv.swap 0 1, by decide⟩
  · exact ⟨Equiv.refl _, by decide⟩

theorem algThreeEdgeWall :
    (edgeFamily algClawGraph).card = 3 ∧ (edgeFamily algTriangleGraph).card = 3 ∧
    SameEDeck algClawGraph algTriangleGraph ∧ ¬ Nonempty (algClawGraph ≃g algTriangleGraph) := by
  have hs : ∀ x, s(x,x) ∉ algClaw := by decide
  have ht : ∀ x, s(x,x) ∉ algTriangle := by decide
  refine ⟨?_, ?_, algEdgeWall algClaw algTriangle _ hs ht (by decide)
    algClawDeletes algTriangleDeletes (by decide) (by decide)⟩
  · rw [algClawGraph, algFromFamily _ hs]
    decide
  · rw [algTriangleGraph, algFromFamily _ ht]
    decide

end GraphReconstructionDeckAndAlgebraicSystems
