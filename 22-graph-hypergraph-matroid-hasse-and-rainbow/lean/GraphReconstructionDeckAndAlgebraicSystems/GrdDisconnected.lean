import GraphReconstructionDeckAndAlgebraicSystems.GrdSplice
import GraphReconstructionDeckAndAlgebraicSystems.GrdDeck
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] {G : SimpleGraph V}

theorem disconnectedReconstruction (hn : 3 ≤ Fintype.card V) (hd : ¬ G.Connected) :
    VertexReconstructible G := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have h : ¬ ∀ a b, G.Reachable a b := fun e => hd ⟨e⟩
  obtain ⟨a, ha⟩ := not_forall.mp h
  obtain ⟨b, hb⟩ := not_forall.mp ha
  let S := Finset.univ.filter (G.Reachable a)
  have em (x) : x ∈ S ↔ G.Reachable a x := by simp [S]
  have hs : S ≠ Finset.univ := fun e => hb ((em b).mp (by rw [e]; exact Finset.mem_univ _))
  have ht : Sᶜ ≠ Finset.univ := by
    intro e
    have he : a ∈ Sᶜ := e.symm ▸ Finset.mem_univ a
    exact Finset.mem_compl.mp he ((em a).mpr SimpleGraph.Reachable.rfl)
  have hu : S ∪ Sᶜ = Finset.univ := by ext; simp
  intro H eq
  obtain ⟨U, W, hw, u, w⟩ := pairedBlocks eq _ _ hs ht hu
  apply spliceBlocks (sameMass hn eq) S Sᶜ U W hu disjoint_compl_right hw u w
  intro x hx y hy e
  exact Finset.mem_compl.mp hy ((em y).mpr (((em x).mp hx).trans e.reachable))

theorem coDisconnectedReconstruction (hn : 3 ≤ Fintype.card V) (hd : ¬ Gᶜ.Connected) :
    VertexReconstructible G := by
  simpa using complementReconstruction (disconnectedReconstruction hn hd)

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] {G H : SimpleGraph V}

theorem connectedRecognizable (hn : 3 ≤ Fintype.card V) (h : SameVDeck G H) :
    G.Connected ↔ H.Connected := by
  constructor
  · intro he
    by_contra k
    have hh : SameVDeck H G := sameVDeck_iff.mpr (sameVDeck_iff.mp h).symm
    obtain ⟨p⟩ := disconnectedReconstruction hn k G hh
    exact k (p.connected_iff.mpr he)
  · intro he
    by_contra k
    obtain ⟨p⟩ := disconnectedReconstruction hn k H h
    exact k (p.connected_iff.mpr he)

end GraphReconstructionDeckAndAlgebraicSystems
