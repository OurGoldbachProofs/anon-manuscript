import PowerReciprocityV2.OddHilbert

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 12000000

namespace OddHilbert

theorem single5 : singleClass 5 := by decide +kernel
theorem single13 : singleClass 13 := by decide +kernel
theorem single17 : singleClass 17 := by decide +kernel

theorem quintic277 : direct 5 test5 := by
  refine direct_of_valid single5 (by norm_num [test5]) ?_ ?_ ?_ valid5 ?_ <;> decide +kernel

theorem thirteenth167 : direct 13 test13 := by
  refine direct_of_valid single13 (by norm_num [test13]) ?_ ?_ ?_ valid13 ?_ <;> decide +kernel

theorem seventeenth2153 : direct 17 test17 := by
  refine direct_of_valid single17 (by norm_num [test17]) ?_ ?_ ?_ valid17 ?_ <;> decide +kernel

#print axioms single5
#print axioms single13
#print axioms single17
#print axioms quintic277
#print axioms thirteenth167
#print axioms seventeenth2153
end OddHilbert
