import PowerReciprocityV3.OddSymbols

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

namespace DiagonalThirtySeven
open OddHilbert

def candidate : Entry := ⟨1500043,908427,3,8,0⟩

theorem zeroClass : singleClass 37 := by decide +kernel

theorem rootAndCharacter : valid 37 2 candidate := by decide +kernel

/-- The finite-field character disagrees with the unique possible class at 37. -/
theorem excludeZero : direct 37 candidate := by
  refine direct_of_valid zeroClass (by norm_num [candidate]) ?_ ?_ ?_
    rootAndCharacter ?_ <;> decide +kernel

theorem translated :
    witness 37 11471 43 101 19 21
      [28,30,2,13,32,7,13,26,15,31,17,20,27,10,24,17,35,22,32,
       19,3,14,23,1,4,15,29,30,8,12,6,9,24,7,30,0,31] := by
  refine ⟨by norm_num, ?_⟩
  decide +kernel

#print axioms zeroClass
#print axioms rootAndCharacter
#print axioms excludeZero
#print axioms translated
end DiagonalThirtySeven
