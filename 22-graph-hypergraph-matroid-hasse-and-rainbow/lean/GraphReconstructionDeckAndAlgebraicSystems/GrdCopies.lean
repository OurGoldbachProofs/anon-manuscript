import GraphReconstructionDeckAndAlgebraicSystems.GrdKelly
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.SetTheory.Cardinal.Finite
import GraphReconstructionDeckAndAlgebraicSystems.GrdProperWeights

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V W : Type}

def copyGraphs (F : SimpleGraph W) (G : SimpleGraph V) (ind : Bool) :=
  {L : SimpleGraph V // Nonempty (F ≃g L) ∧ L ≤ G ∧ (ind = true → G ≤ L)}

noncomputable def copiesOn (F : SimpleGraph W) (ind : Bool) (G : SimpleGraph V)
    (S : Finset V) : ℕ := Nat.card (copyGraphs F (G.induce (S : Set V)) ind)

def graphTransport (p : V ≃ W) : SimpleGraph V ≃ SimpleGraph W where
  toFun L := L.comap p.symm
  invFun L := L.comap p
  left_inv L := by ext; simp
  right_inv L := by ext; simp

theorem graphTransport_le (p : V ≃ W) (L K : SimpleGraph V) :
    graphTransport p L ≤ graphTransport p K ↔ L ≤ K := by
  constructor
  · intro h a b e
    have hx : L.Adj (p.symm (p a)) (p.symm (p b)) := by simpa using e
    have hy : K.Adj (p.symm (p a)) (p.symm (p b)) := h hx
    simpa using hy
  · exact fun h _ _ e => h e

theorem copyGraphsIso {U : Type} (F : SimpleGraph U) {A : SimpleGraph V} {B : SimpleGraph W}
    (ind : Bool) (p : A ≃g B) : Nonempty (copyGraphs F A ind ≃ copyGraphs F B ind) := by
  let q := p.toEquiv
  have e : graphTransport q A = B := by
    ext a b
    change A.Adj (p.symm a) (p.symm b) ↔ B.Adj a b
    exact p.symm.map_rel_iff
  refine ⟨Equiv.subtypeEquiv (graphTransport q) ?_⟩
  intro L
  have he : Nonempty (F ≃g L) ↔ Nonempty (F ≃g graphTransport q L) := by
    let t : graphTransport q L ≃g L := SimpleGraph.Iso.comap q.symm L
    exact ⟨fun ⟨s⟩ => ⟨t.symm.comp s⟩, fun ⟨s⟩ => ⟨t.comp s⟩⟩
  simp only [← e, graphTransport_le, he]

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V W : Type}

theorem copiesLocal (F : SimpleGraph W) (ind : Bool) : LocalWeight (V := V) (copiesOn F ind) := by
  intro A B p S e
  let q : A.induce (S : Set V) ≃g B.induce (S.map p.toEmbedding : Set V) :=
    ⟨Finset.equivMap p.toEmbedding S, fun {a b} => (e a a.property b b.property).symm⟩
  exact Nat.card_congr (copyGraphsIso F ind q).some

variable [Fintype V] [Fintype W] [DecidableEq V]

noncomputable def subgraphCount (F : SimpleGraph W) (G : SimpleGraph V) (ind : Bool) : ℕ :=
  layer (copiesOn F ind G) (Fintype.card W)

noncomputable def subgraphCardCount (F : SimpleGraph W) (G : SimpleGraph V)
    (ind : Bool) (v : V) : ℕ :=
  deletedLayer (copiesOn F ind G) (Fintype.card W) v

theorem kellyLemma (F : SimpleGraph W) (G : SimpleGraph V) (ind : Bool) :
    ∑ v, subgraphCardCount F G ind v =
      (Fintype.card V - Fintype.card W) * subgraphCount F G ind :=
  kellyExact _ _

theorem kellyQuotient (F : SimpleGraph W) (G : SimpleGraph V) (ind : Bool)
    (h : Fintype.card W < Fintype.card V) :
    subgraphCount F G ind = (∑ v, subgraphCardCount F G ind v) /
      (Fintype.card V - Fintype.card W) := kellyNat _ h

theorem kellyInvariant (F : SimpleGraph W) {G H : SimpleGraph V} (ind : Bool)
    (hs : Fintype.card W < Fintype.card V) (h : SameVDeck G H) :
    subgraphCount F G ind = subgraphCount F H ind :=
  kellyLayer h _ (copiesLocal F ind) hs

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type}

theorem copiesWrongSize {W : Type} [Fintype W] (F : SimpleGraph W) (ind : Bool)
    (A : SimpleGraph V) (S : Finset V) (h : S.card ≠ Fintype.card W) :
    copiesOn F ind A S = 0 := by
  have ee : IsEmpty (copyGraphs F (A.induce (S : Set V)) ind) := by
    constructor
    intro c
    obtain ⟨p⟩ := c.property.1
    exact h ((Fintype.card_coe S).symm.trans (Fintype.card_congr p.toEquiv).symm)
  unfold copiesOn
  exact Nat.card_eq_zero.mpr (Or.inl ee)

variable {I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

theorem kocaySubgraphs {W : I → Type} [∀ i, Fintype (W i)] (F : ∀ i, SimpleGraph (W i))
    (small : ∀ i, Fintype.card (W i) < Fintype.card V)
    {G H : SimpleGraph V} (h : SameVDeck G H) (ind : Bool) :
    coverWeight (fun i => copiesOn (F i) ind) G Finset.univ =
    coverWeight (fun i => copiesOn (F i) ind) H Finset.univ := by
  apply properKocay h _ (fun i => copiesLocal (F i) ind)
  exact fun i A => copiesWrongSize _ _ A _ (by rw [Finset.card_univ]; exact (small i).ne')

end GraphReconstructionDeckAndAlgebraicSystems
