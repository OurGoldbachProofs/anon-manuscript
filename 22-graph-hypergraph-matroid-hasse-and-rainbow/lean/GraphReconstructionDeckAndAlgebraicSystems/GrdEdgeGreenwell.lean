import GraphReconstructionDeckAndAlgebraicSystems.GrdEdgeRootSum
import GraphReconstructionDeckAndAlgebraicSystems.GrdEdgeRecurrence

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] [DecidableEq V]

theorem edgePositive_iff (G : SimpleGraph V) (v : V) :
    0 < edgeDegree (edgeFamily G) v ↔ ∃ w, G.Adj v w := by
  rw [edgeDegree_pos_iff]
  constructor
  · rintro ⟨e,he,hv⟩
    induction e using Sym2.ind with
    | _ a b =>
      rw [edgeFamily_adj] at he
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact ⟨_,he⟩
      · exact ⟨_,he.symm⟩
  · rintro ⟨w,hw⟩
    exact ⟨s(v,w), (edgeFamily_adj G _ _).mpr hw, Sym2.mem_iff.mpr (.inl rfl)⟩

-- The two-sided version requires no lower bound on the number of edges.
theorem edgeGreenwell_pair {G H : SimpleGraph V} (h : SameEDeck G H)
    (hg : ∀ v, ∃ w, G.Adj v w) (hh : ∀ v, ∃ w, H.Adj v w) : SameVDeck G H := by
  obtain ⟨p,hp⟩ := edgeCardMark_match h
    (fun v => (edgePositive_iff G v).mpr (hg v)) (fun v => (edgePositive_iff H v).mpr (hh v))
  exact ⟨p, fun v => edgeCardMark_iso (hp v)⟩

theorem edgeGreenwell_deck {G H : SimpleGraph V} (h : SameEDeck G H)
    (hm : 4 ≤ (edgeFamily G).card) (hg : ∀ v, ∃ w, G.Adj v w) : SameVDeck G H := by
  have hp := edgePositive_transfer h hm (fun v => (edgePositive_iff G v).mpr (hg v))
  exact edgeGreenwell_pair h hg (fun v => (edgePositive_iff H v).mp (hp v))

theorem edgeGreenwell (G : SimpleGraph V)
    (hm : 4 ≤ (edgeFamily G).card) (hg : ∀ v, ∃ w, G.Adj v w)
    (hv : VertexReconstructible G) : EdgeReconstructible G :=
  fun H h => hv H (edgeGreenwell_deck h hm hg)

end GraphReconstructionDeckAndAlgebraicSystems
