import GraphReconstructionDeckAndAlgebraicSystems.GrdTreeImprove
import GraphReconstructionDeckAndAlgebraicSystems.GrdSeparated

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} {G H : SimpleGraph V} {p : Equiv.Perm V} {c a : V}

variable [Fintype V]

theorem treeOfDegreeBound (hc : G.Connected) (h : ∀ x, valence G x ≤ 2)
    (hl : ∃ x, valence G x < 2) : G.IsTree := by
  classical
  obtain ⟨v,hv⟩ := hl
  have he : dartMass G < ∑ _ : V, (2 : ℕ) :=
    Finset.sum_lt_sum (fun x _ => h x) ⟨v, Finset.mem_univ v, hv⟩
  rw [dartMass_eq, SimpleGraph.edgeFinset_card, Finset.sum_const, Finset.card_univ,
    smul_eq_mul] at he
  refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hc, ?_⟩
  have hn := hc.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hn ⊢
  omega

theorem treeMaxDegreeTwo (hn : 3 ≤ Fintype.card V)
    (h : ∀ x, valence G x ≤ 2) : VertexReconstructible G := by
  by_cases hc : G.Connected
  · by_cases hl : ∃ x, valence G x < 2
    · exact treePath hn (treeOfDegreeBound hc h hl) h
    · push Not at hl
      apply separatedDegrees hn
      intro x y
      have := h x
      have := hl y
      omega
  · exact disconnectedReconstruction hn hc

end GraphReconstructionDeckAndAlgebraicSystems
