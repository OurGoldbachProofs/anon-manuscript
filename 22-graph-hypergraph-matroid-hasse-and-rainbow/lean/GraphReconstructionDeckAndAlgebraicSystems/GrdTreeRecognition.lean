import GraphReconstructionDeckAndAlgebraicSystems.GrdDisconnected
import Mathlib.Combinatorics.SimpleGraph.Acyclic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} {G H : SimpleGraph V} {p : Equiv.Perm V} {c a : V}

def TreeCardMap (G H : SimpleGraph V) (c : V) (p : Equiv.Perm V) : Prop :=
  ∀ x y, x ≠ c → y ≠ c → (G.Adj x y ↔ H.Adj (p x) (p y))

variable [Fintype V]

theorem treeRecognizable (hn : 3 ≤ Fintype.card V) (h : SameVDeck G H) :
    G.IsTree ↔ H.IsTree := by
  classical
  have he := edgeCount_vDeck hn h
  rw [SimpleGraph.edgeFinset_card, SimpleGraph.edgeFinset_card] at he
  rw [SimpleGraph.isTree_iff_connected_and_card, SimpleGraph.isTree_iff_connected_and_card,
    Nat.card_eq_fintype_card (α := G.edgeSet), Nat.card_eq_fintype_card (α := H.edgeSet), he,
    connectedRecognizable hn h]

theorem treeTwoNeighbors {x y z t : V} (hv : valence G x ≤ 2)
    (hy : G.Adj x y) (hz : G.Adj x z) (hne : y ≠ z) (ht : G.Adj x t) :
    t = y ∨ t = z := by
  classical
  rw [valence_degree, ← SimpleGraph.card_neighborFinset_eq_degree] at hv
  have hs : ({y,z} : Finset V) ⊆ G.neighborFinset x := by
    simp [Finset.insert_subset_iff, hy, hz]
  have he := Finset.eq_of_subset_of_card_le hs (hv.trans (Finset.card_pair hne).ge)
  have hm := (G.mem_neighborFinset x t).mpr ht
  rw [← he] at hm
  simpa using hm

end GraphReconstructionDeckAndAlgebraicSystems
