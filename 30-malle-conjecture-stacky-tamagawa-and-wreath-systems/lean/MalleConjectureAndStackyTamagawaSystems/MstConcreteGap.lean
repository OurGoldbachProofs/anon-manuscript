import Mathlib.Tactic.NormNum.Prime
import MalleConjectureAndStackyTamagawaSystems.MstFifthRoots
import MalleConjectureAndStackyTamagawaSystems.MstPermFiberBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

local instance fivePrime : Fact (Nat.Prime 5) := ⟨by norm_num⟩

theorem fifthRootsComparison :
    permPowerCount (cyclicWreath 5 8) 4 (residuePowers (⊤ : Subgroup (ZMod 5)ˣ)) =
      liftMaximum 8 4 ∧ liftMaximum 8 4 < Nat.gcd 8 4 := by
  have h := cyclicWreath_power_count (n := 5) (p := 5) (by decide)
    ((show Nat.Prime 5 by norm_num).minFac_eq) 8 ⊤
  change permPowerCount (cyclicWreath 5 8) 4 _ = primeLabels 5 ⊤ at h
  rw [h,rationalPrimeLabels,show liftMaximum 8 4 = 1 from fifthRootsEighthDegree.2.1]
  decide

theorem thirdRootsComparison :
    permPowerCount (cyclicWreath 3 2) 2 (residuePowers (⊥ : Subgroup (ZMod 3)ˣ)) =
      liftMaximum 2 2 ∧ liftMaximum 2 2 > liftMaximum 4 2 := by
  rw [klueners_permutation_jump.2.1,show liftMaximum 2 2 = 2 from thirdRootsQuadratic,
    show liftMaximum 4 2 = 1 from thirdRootsFourthDegree.1]
  decide

end MalleConjectureAndStackyTamagawaSystems
