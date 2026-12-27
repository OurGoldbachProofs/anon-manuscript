import Mathlib
import ErdosGyarfasPowerOfTwoCycles.EgpMinimal
import ErdosGyarfasPowerOfTwoCycles.EgpSearch

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ErdosGyarfasPowerOfTwoCycles

set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

def incidenceRows : Fin 78 → List (Fin 78) :=
  ![[26, 27, 58, 71],
    [28, 29, 60, 73],
    [30, 31, 62, 75],
    [32, 33, 64, 77],
    [34, 35, 53, 66],
    [36, 37, 55, 68],
    [38, 39, 57, 70],
    [40, 41, 59, 72],
    [42, 43, 61, 74],
    [44, 45, 63, 76],
    [46, 47, 52, 65],
    [48, 49, 54, 67],
    [50, 51, 56, 69],
    [26, 51, 52, 53],
    [27, 28, 54, 55],
    [29, 30, 56, 57],
    [31, 32, 58, 59],
    [33, 34, 60, 61],
    [35, 36, 62, 63],
    [37, 38, 64, 65],
    [39, 40, 66, 67],
    [41, 42, 68, 69],
    [43, 44, 70, 71],
    [45, 46, 72, 73],
    [47, 48, 74, 75],
    [49, 50, 76, 77],
    [0, 27, 13],
    [0, 26, 14],
    [1, 29, 14],
    [1, 28, 15],
    [2, 31, 15],
    [2, 30, 16],
    [3, 33, 16],
    [3, 32, 17],
    [4, 35, 17],
    [4, 34, 18],
    [5, 37, 18],
    [5, 36, 19],
    [6, 39, 19],
    [6, 38, 20],
    [7, 41, 20],
    [7, 40, 21],
    [8, 43, 21],
    [8, 42, 22],
    [9, 45, 22],
    [9, 44, 23],
    [10, 47, 23],
    [10, 46, 24],
    [11, 49, 24],
    [11, 48, 25],
    [12, 51, 25],
    [12, 50, 13],
    [13, 53, 10],
    [13, 52, 4],
    [14, 55, 11],
    [14, 54, 5],
    [15, 57, 12],
    [15, 56, 6],
    [16, 59, 0],
    [16, 58, 7],
    [17, 61, 1],
    [17, 60, 8],
    [18, 63, 2],
    [18, 62, 9],
    [19, 65, 3],
    [19, 64, 10],
    [20, 67, 4],
    [20, 66, 11],
    [21, 69, 5],
    [21, 68, 12],
    [22, 71, 6],
    [22, 70, 0],
    [23, 73, 7],
    [23, 72, 1],
    [24, 75, 8],
    [24, 74, 2],
    [25, 77, 9],
    [25, 76, 3]]

abbrev incidenceGraph := rowGraph incidenceRows

theorem incidenceData : ∀ x, (incidenceRows x).Nodup ∧
    (incidenceRows x).length = (if x.val < 26 then 4 else 3) ∧
    (∀ y ∈ incidenceRows x, x ∈ incidenceRows y ∧ x ≠ y) ∧
    ((incidenceRows x).filter (fun y => decide (y.val < 26))).length =
      (if x.val < 26 then 0 else 2) := by decide +kernel

theorem incidenceNbr (x : Fin 78) :
    nbr incidenceGraph Finset.univ x = (incidenceRows x).toFinset := by
  ext y
  simp only [memNbr, Finset.mem_univ, true_and, List.mem_toFinset]
  exact ⟨fun h => h.1, fun h => ⟨h,(incidenceData x).2.2.1 y h⟩⟩

theorem incidenceDegree (x : Fin 78) :
    (nbr incidenceGraph Finset.univ x).card = if x.val < 26 then 4 else 3 := by
  rw [incidenceNbr,List.toFinset_card_of_nodup (incidenceData x).1,(incidenceData x).2.1]

theorem incidenceMin : MinThree incidenceGraph := by
  refine ⟨inferInstance,fun x => ?_⟩
  rw [incidenceDegree]
  split <;> decide

theorem incidenceLow : (low incidenceGraph).card = 52 := by
  have e : low incidenceGraph = Finset.univ.filter (fun x : Fin 78 => 26 ≤ x.val) := by
    ext x
    simp [memLow,incidenceDegree]
  rw [e]
  decide +kernel

theorem incidenceProfile (x : Fin 78) :
    (nbr incidenceGraph (high incidenceGraph) x).card = if x.val < 26 then 0 else 2 := by
  have e : nbr incidenceGraph (high incidenceGraph) x =
      ((incidenceRows x).filter (fun y => decide (y.val < 26))).toFinset := by
    ext y
    have a : incidenceGraph.Adj x y ↔ y ∈ incidenceRows x :=
      ⟨fun h => h.1, fun h => ⟨h,(incidenceData x).2.2.1 y h⟩⟩
    simp only [memNbr,memHigh,incidenceDegree,a,List.mem_toFinset,List.mem_filter,
      decide_eq_true_eq]
    split <;> grind
  rw [e, List.toFinset_card_of_nodup ((incidenceData x).1.filter _)]
  exact (incidenceData x).2.2.2

theorem incidenceAvoidsFour : ¬ HasCycle incidenceGraph 4 :=
  excludeSound (n := 3) incidenceRows (by decide +kernel)

theorem incidenceAvoidsEight : ¬ HasCycle incidenceGraph 8 :=
  excludeSound (n := 7) incidenceRows (by decide +kernel)

theorem incidenceSixteen : HasCycle incidenceGraph 16 :=
  cycleFromList 0 [26,27,14,28,1,29,15,30,2,62,63,9,44,22,71] rfl
    (by decide) (by decide +kernel) (by decide +kernel)

end ErdosGyarfasPowerOfTwoCycles

#print axioms ErdosGyarfasPowerOfTwoCycles.incidenceData
#print axioms ErdosGyarfasPowerOfTwoCycles.incidenceNbr
#print axioms ErdosGyarfasPowerOfTwoCycles.incidenceDegree
#print axioms ErdosGyarfasPowerOfTwoCycles.incidenceMin
#print axioms ErdosGyarfasPowerOfTwoCycles.incidenceLow
#print axioms ErdosGyarfasPowerOfTwoCycles.incidenceProfile
#print axioms ErdosGyarfasPowerOfTwoCycles.incidenceAvoidsFour
#print axioms ErdosGyarfasPowerOfTwoCycles.incidenceAvoidsEight
#print axioms ErdosGyarfasPowerOfTwoCycles.incidenceSixteen
