import VizingCartesianDominationSystems.VcdCutPieces
import VizingCartesianDominationSystems.VcdOrders
import VizingCartesianDominationSystems.VcdChordal
import VizingCartesianDominationSystems.VcdTwoBudget
import VizingCartesianDominationSystems.VcdCycles

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

def Unsplit (G : SimpleGraph V) :=
  ∀ S, Sealed G S → S.Nonempty → rest S = ∅

theorem necessary_four (hg : gamma G = 4) (hf : ¬ Sharp G H) :
    Unsplit G ∧ rho G ≤ 2 ∧ ¬ Chordal G ∧ 4 ≤ gamma H ∧ rho H + 2 ≤ gamma H ∧
      ¬ Chordal H ∧ min (Fintype.card V) (Fintype.card W) < 4 * gamma H := by
  have hf' : ¬ Sharp H G := fun h => hf (sharp_comm.mpr h)
  have a : ¬ 3 ≤ rho G := fun h => hf (rank_four_pack hg h H)
  have b : ¬ gamma H ≤ 3 := fun h => hf' (small h G)
  have c : ¬ gamma H ≤ rho H + 1 := fun h => hf' (plus_one h G)
  refine ⟨?_,by omega,fun h => hf (chordal h H),by omega,by omega,fun h => hf' (chordal h G),?_⟩
  · intro S hs ha
    by_contra h
    exact hf (four_split hg hs ha (Finset.nonempty_iff_ne_empty.mpr h) H)
  · by_contra! hi
    exact hf (show Sharp G H from by unfold Sharp; rw [hg]; exact hi.trans (min_order G H))

end VizingCartesianDominationSystems
