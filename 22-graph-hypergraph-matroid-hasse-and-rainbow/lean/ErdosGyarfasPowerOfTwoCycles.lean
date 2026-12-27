import Mathlib
import ErdosGyarfasPowerOfTwoCycles.EgpRegular
import ErdosGyarfasPowerOfTwoCycles.EgpWitnesses
import ErdosGyarfasPowerOfTwoCycles.EgpPermutations
import ErdosGyarfasPowerOfTwoCycles.EgpParity
import ErdosGyarfasPowerOfTwoCycles.EgpHaar
import ErdosGyarfasPowerOfTwoCycles.EgpSharp
import ErdosGyarfasPowerOfTwoCycles.EgpSurface
import ErdosGyarfasPowerOfTwoCycles.EgpLocal
import ErdosGyarfasPowerOfTwoCycles.EgpLayers

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ErdosGyarfasPowerOfTwoCycles

theorem structuralBounds {V : Type*} [Fintype V] (G : SimpleGraph V) (h : Minimal G) :
    (2 * Fintype.card V + 4 + excess G ≤ 3 * (low G).card) ∧
    (6 ≤ (high G).card → 2 * Fintype.card V + 6 + excess G ≤ 3 * (low G).card) ∧
    (8 * Fintype.card V ≤ 11 * (low G).card + (markedLeaves G).card) := by
  have a := starFraction G h
  exact ⟨evenGlobal G h,evenTail G h,by omega⟩

theorem localCountermodel :
    MinThree incidenceGraph ∧
    (∀ x ∈ high incidenceGraph, ∀ y ∈ high incidenceGraph, ¬ incidenceGraph.Adj x y) ∧
    (∀ x ∈ low incidenceGraph, (nbr incidenceGraph (high incidenceGraph) x).card = 2) ∧
    3 * (low incidenceGraph).card = 2 * Fintype.card (Fin 78) ∧
    ¬ HasCycle incidenceGraph 4 ∧ ¬ HasCycle incidenceGraph 8 ∧
    HasPowerOfTwoCycle incidenceGraph := by
  refine ⟨incidenceMin, ?_, ?_, by rw [incidenceLow]; decide, incidenceAvoidsFour,
    incidenceAvoidsEight, 4,by decide,incidenceSixteen⟩
  · intro x hx y hy e
    have h := incidenceProfile x
    rw [memHigh, incidenceDegree] at hx
    have pos := Finset.card_pos.mpr (show (nbr incidenceGraph (high incidenceGraph) x).Nonempty
      from ⟨y,(memNbr _ _ _ _).mpr ⟨hy,e⟩⟩)
    split_ifs at hx h <;> omega
  · intro x hx
    rw [memLow,incidenceDegree] at hx
    rw [incidenceProfile]
    split_ifs at hx ⊢ <;> omega

end ErdosGyarfasPowerOfTwoCycles

#print axioms ErdosGyarfasPowerOfTwoCycles.structuralBounds
#print axioms ErdosGyarfasPowerOfTwoCycles.localCountermodel
