import PowerReciprocityV3.OddSymbols

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 4096

namespace HighPrimeObstruction
open OddHilbert

def example41 : Entry := ⟨1262017,1248854,5,26,0⟩

theorem unique41 : singleClass 41 := by decide +kernel

theorem sign41 : valid 41 2 example41 := by decide +kernel

theorem obstruction41 : direct 41 example41 := by
  refine direct_of_valid unique41 (by norm_num [example41]) ?_ ?_ ?_ sign41 ?_
  all_goals decide +kernel

theorem translate41 :
    witness 41 17467 78 90 38 4
      [26, 7, 22, 12, 40, 1, 39, 16, 37, 30, 28, 19, 17, 19, 14, 25, 11, 17, 13, 21, 23, 17, 40, 18, 29, 12, 32, 17, 40, 38, 25, 8, 30, 11, 11, 21, 7, 3, 6, 5, 13] := by
  refine ⟨by norm_num, ?_⟩
  decide +kernel

def example43 : Entry := ⟨27071731,18936056,3,26,0⟩

theorem unique43 : singleClass 43 := by decide +kernel

theorem sign43 : valid 43 2 example43 := by decide +kernel

theorem obstruction43 : direct 43 example43 := by
  refine direct_of_valid unique43 (by norm_num [example43]) ?_ ?_ ?_ sign43 ?_
  all_goals decide +kernel

theorem translate43 :
    witness 43 5419 2 291 13 5
      [0, 21, 4, 20, 40, 20, 4, 36, 13, 2, 21, 34, 41, 21, 38, 16, 40, 32, 37, 11, 8, 29, 12, 42, 4, 5, 24, 15, 35, 6, 0, 38, 22, 3, 36, 5, 25, 21, 13, 22, 9, 25, 10] := by
  refine ⟨by norm_num, ?_⟩
  decide +kernel

#print axioms unique41
#print axioms sign41
#print axioms obstruction41
#print axioms translate41
#print axioms unique43
#print axioms sign43
#print axioms obstruction43
#print axioms translate43
end HighPrimeObstruction
