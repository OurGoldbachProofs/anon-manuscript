import GraphReconstructionDeckAndAlgebraicSystems.GrdVertex

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} {G H : SimpleGraph V}

def cardLabel (G : SimpleGraph V) (v : V) : Set (SimpleGraph V × V) :=
  {z | CardIso G z.1 v z.2}

theorem cardLabel_iff (v w : V) :
    cardLabel G v = cardLabel H w ↔ CardIso G H v w := by
  constructor
  · intro h
    change (H, w) ∈ cardLabel G v
    rw [h]
    exact cardRefl _ _
  · intro h
    exact Set.ext fun _ => ⟨cardTrans (cardSymm h), cardTrans h⟩

def vDeck [Fintype V] (G : SimpleGraph V) : Multiset (Set (SimpleGraph V × V)) :=
  Finset.univ.val.map (cardLabel G)

theorem sameVDeck_iff [Fintype V] : SameVDeck G H ↔ vDeck G = vDeck H := by
  simp only [SameVDeck, vDeck, labelMultiset, cardLabel_iff]

theorem vertexIsoDeck (p : G ≃g H) : SameVDeck G H :=
  ⟨p.toEquiv, fun _ => ⟨p.toEquiv, rfl, fun _ _ _ _ => p.map_rel_iff.symm⟩⟩

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} {G H : SimpleGraph V}

theorem cardComplement {v w : V} (e : CardIso G H v w) : CardIso Gᶜ Hᶜ v w := by
  obtain ⟨p, rfl, hp⟩ := e
  exact ⟨p, rfl, fun a b ha hb => by simp [SimpleGraph.compl_adj, hp a b ha hb]⟩

theorem complementDeck (h : SameVDeck G H) : SameVDeck Gᶜ Hᶜ := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun v => cardComplement (hp v)⟩

theorem complementReconstruction (h : VertexReconstructible G) : VertexReconstructible Gᶜ := by
  intro K e
  have ht := complementDeck e
  rw [compl_compl] at ht
  obtain ⟨p⟩ := h _ ht
  refine ⟨⟨p.toEquiv, ?_⟩⟩
  intro a b
  change K.Adj (p a) (p b) ↔ Gᶜ.Adj a b
  have he : Kᶜ.Adj (p a) (p b) ↔ G.Adj a b := p.map_rel_iff
  rw [SimpleGraph.compl_adj] at he ⊢
  by_cases eq : a = b
  · simp [eq]
  · simp [p.injective.ne eq, eq] at he ⊢
    exact he.not.symm.trans not_not |>.symm

end GraphReconstructionDeckAndAlgebraicSystems
