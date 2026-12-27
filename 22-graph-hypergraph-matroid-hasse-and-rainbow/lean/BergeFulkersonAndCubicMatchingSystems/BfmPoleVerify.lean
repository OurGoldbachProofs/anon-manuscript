import BergeFulkersonAndCubicMatchingSystems.BfmPoleSound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
theorem Wcase0 : checkW 0 = true := by decide +kernel
theorem Wcase1 : checkW 1 = true := by decide +kernel
theorem Wcase2 : checkW 2 = true := by decide +kernel
theorem Wcase3 : checkW 3 = true := by decide +kernel
theorem Wcase4 : checkW 4 = true := by decide +kernel
theorem Wcase5 : checkW 5 = true := by decide +kernel
theorem Wcase6 : checkW 6 = true := by decide +kernel
theorem Wcase7 : checkW 7 = true := by decide +kernel
theorem Wcase8 : checkW 8 = true := by decide +kernel
theorem Wcase9 : checkW 9 = true := by decide +kernel
theorem Wcase10 : checkW 10 = true := by decide +kernel
theorem Wcase11 : checkW 11 = true := by decide +kernel
theorem Wcase12 : checkW 12 = true := by decide +kernel
theorem Wcase13 : checkW 13 = true := by decide +kernel
theorem Wcase14 : checkW 14 = true := by decide +kernel

theorem certifyW (x : Nat) (h : x < 15) : checkW x = true := by
  have full : allBelow 15 checkW = true := by
    simp only [allBelow, Wcase0, Wcase1, Wcase2, Wcase3, Wcase4, Wcase5, Wcase6, Wcase7, Wcase8, Wcase9, Wcase10, Wcase11, Wcase12, Wcase13, Wcase14, Bool.and_self]
  exact applyBelow h full

theorem Fcase0 : checkF 0 = true := by decide +kernel
theorem Fcase1 : checkF 1 = true := by decide +kernel
theorem Fcase2 : checkF 2 = true := by decide +kernel
theorem Fcase3 : checkF 3 = true := by decide +kernel
theorem Fcase4 : checkF 4 = true := by decide +kernel
theorem Fcase5 : checkF 5 = true := by decide +kernel
theorem Fcase6 : checkF 6 = true := by decide +kernel
theorem Fcase7 : checkF 7 = true := by decide +kernel
theorem Fcase8 : checkF 8 = true := by decide +kernel
theorem Fcase9 : checkF 9 = true := by decide +kernel
theorem Fcase10 : checkF 10 = true := by decide +kernel
theorem Fcase11 : checkF 11 = true := by decide +kernel
theorem Fcase12 : checkF 12 = true := by decide +kernel
theorem Fcase13 : checkF 13 = true := by decide +kernel
theorem Fcase14 : checkF 14 = true := by decide +kernel

theorem certifyF (x : Nat) (h : x < 15) : checkF x = true := by
  have full : allBelow 15 checkF = true := by
    simp only [allBelow, Fcase0, Fcase1, Fcase2, Fcase3, Fcase4, Fcase5, Fcase6, Fcase7, Fcase8, Fcase9, Fcase10, Fcase11, Fcase12, Fcase13, Fcase14, Bool.and_self]
  exact applyBelow h full

theorem Ringcase0 : checkRing 0 = true := by decide +kernel
theorem Ringcase1 : checkRing 1 = true := by decide +kernel
theorem Ringcase2 : checkRing 2 = true := by decide +kernel
theorem Ringcase3 : checkRing 3 = true := by decide +kernel
theorem Ringcase4 : checkRing 4 = true := by decide +kernel
theorem Ringcase5 : checkRing 5 = true := by decide +kernel
theorem Ringcase6 : checkRing 6 = true := by decide +kernel
theorem Ringcase7 : checkRing 7 = true := by decide +kernel
theorem Ringcase8 : checkRing 8 = true := by decide +kernel
theorem Ringcase9 : checkRing 9 = true := by decide +kernel
theorem Ringcase10 : checkRing 10 = true := by decide +kernel
theorem Ringcase11 : checkRing 11 = true := by decide +kernel
theorem Ringcase12 : checkRing 12 = true := by decide +kernel
theorem Ringcase13 : checkRing 13 = true := by decide +kernel
theorem Ringcase14 : checkRing 14 = true := by decide +kernel

theorem certifyRing (x : Nat) (h : x < 15) : checkRing x = true := by
  have full : allBelow 15 checkRing = true := by
    simp only [allBelow, Ringcase0, Ringcase1, Ringcase2, Ringcase3, Ringcase4, Ringcase5, Ringcase6, Ringcase7, Ringcase8, Ringcase9, Ringcase10, Ringcase11, Ringcase12, Ringcase13, Ringcase14, Bool.and_self]
  exact applyBelow h full

end Bfm
