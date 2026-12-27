import Mathlib
import ErdosGyarfasPowerOfTwoCycles.EgpSearch

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ErdosGyarfasPowerOfTwoCycles

set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

def petersenRows : Fin 10 → List (Fin 10) :=
  ![[1,4,5],[0,2,6],[1,3,7],[2,4,8],[0,3,9],
    [0,7,8],[1,8,9],[2,5,9],[3,5,6],[4,6,7]]

def markstromRows : Fin 24 → List (Fin 24) :=
  ![[1,2,21],[0,2,6],[0,1,5],[4,5,13],[3,5,6],[2,3,4],[1,4,17],
    [8,9,22],[7,9,13],[7,8,12],[11,12,20],[10,12,13],[9,10,11],[3,8,11],
    [15,16,23],[14,16,20],[14,15,19],[6,18,19],[17,19,20],[16,17,18],
    [10,15,18],[0,22,23],[7,21,23],[14,21,22]]

abbrev petersen := rowGraph petersenRows
abbrev markstrom := rowGraph markstromRows

theorem petersenWall : Cubic petersen ∧ ¬ HasCycle petersen 4 ∧ HasCycle petersen 8 := by
  refine ⟨cubicRows petersenRows ?_, excludeSound (n := 3) petersenRows ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · exact cycleFromList 0 [1,2,3,4,9,7,5] rfl (by decide) (by decide +kernel)
      (by decide +kernel)

theorem markstromCubic : Cubic markstrom := cubicRows markstromRows (by decide +kernel)

theorem markstromFour : ¬ HasCycle markstrom 4 :=
  excludeSound (n := 3) markstromRows (by decide +kernel)

theorem markstromEight : ¬ HasCycle markstrom 8 :=
  excludeSound (n := 7) markstromRows (by decide +kernel)

theorem markstromSixteen : HasCycle markstrom 16 :=
  cycleFromList 0 [1,2,5,3,4,6,17,18,19,16,15,14,23,22,21] rfl (by decide)
    (by decide +kernel) (by decide +kernel)

theorem markstromPower (k : ℕ) (hk : 2 ≤ k) : HasCycle markstrom (2^k) ↔ k = 4 := by
  constructor
  · intro h
    obtain ⟨_, f, hi, _⟩ := cycleCriterion.mp h
    have bound : 2^k ≤ 24 := by simpa using Fintype.card_le_of_injective f hi
    have h5 : k < 5 := by
      by_contra! hl
      have : (2:ℕ)^5 ≤ 2^k := Nat.pow_le_pow_right (by decide) hl
      omega
    interval_cases k
    · exact (markstromFour h).elim
    · exact (markstromEight h).elim
    · rfl
  · rintro rfl
    exact markstromSixteen

end ErdosGyarfasPowerOfTwoCycles

#print axioms ErdosGyarfasPowerOfTwoCycles.petersenWall
#print axioms ErdosGyarfasPowerOfTwoCycles.markstromCubic
#print axioms ErdosGyarfasPowerOfTwoCycles.markstromFour
#print axioms ErdosGyarfasPowerOfTwoCycles.markstromEight
#print axioms ErdosGyarfasPowerOfTwoCycles.markstromSixteen
#print axioms ErdosGyarfasPowerOfTwoCycles.markstromPower
