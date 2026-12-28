import CaccettaHaggkvistFlagAlgebraSystems.ChcMarks

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

def num : ℤ := 346048
def den : ℤ := 1000000
def tanNum : ℤ := 38000

theorem den_pos : 0 < den := by decide
theorem num_pos : 0 < num := by decide
theorem tan_pos : 0 < tanNum := by decide

def pairWeight : ℕ := 10569111847118

def excessWeight : Mark → Mark → Mark → ℕ
  | .blank, .blank, .blank => 7406369088922
  | .blank, .blank, .arrow => 1702480613973
  | .blank, .blank, .back => 1702480613973
  | .blank, .arrow, .blank => 10394681909563
  | .blank, .arrow, .arrow => 3552624706372
  | .blank, .arrow, .back => 1477115
  | .blank, .back, .blank => 19352781887309
  | .blank, .back, .arrow => 10475869966207
  | .blank, .back, .back => 13221857299650
  | .arrow, .blank, .blank => 10394681909563
  | .arrow, .blank, .arrow => 1477115
  | .arrow, .blank, .back => 3552624706372
  | .arrow, .arrow, .blank => 10866324505125
  | .arrow, .arrow, .arrow => 360238233
  | .arrow, .arrow, .back => 360238233
  | .arrow, .back, .blank => 15456013358268
  | .arrow, .back, .arrow => 57701033874141
  | .arrow, .back, .back => 2412672
  | .back, .blank, .blank => 19352781887309
  | .back, .blank, .arrow => 13221857299650
  | .back, .blank, .back => 10475870417780
  | .back, .arrow, .blank => 15456013428217
  | .back, .arrow, .arrow => 2412672
  | .back, .arrow, .back => 57701033874141
  | .back, .back, .blank => 5419387489785
  | .back, .back, .arrow => 10808415
  | .back, .back, .back => 10808415

def indWeight : Mark → ℕ
  | .blank => 10296562697809
  | .arrow => 24861159645132
  | .back => 24861159645132

def vec0 : Mark → Mark → ℤ
  | .blank, .blank => 1600923
  | .blank, .arrow => 1137749
  | .blank, .back => -327817
  | .arrow, .blank => 1137749
  | .arrow, .arrow => 492838
  | .arrow, .back => -659224
  | .back, .blank => -327817
  | .back, .arrow => -659224
  | .back, .back => -1898083

def vec1 : Mark → Mark → ℤ
  | .blank, .blank => -4340616
  | .blank, .arrow => -2917100
  | .blank, .back => -284324
  | .arrow, .blank => -3040126
  | .arrow, .arrow => 272099
  | .arrow, .back => 2149731
  | .back, .blank => 321929
  | .back, .arrow => 0
  | .back, .back => 3617589

def vec2 : Mark → Mark → ℤ
  | .blank, .blank => -162442
  | .blank, .arrow => -1032845
  | .blank, .back => -1287507
  | .arrow, .blank => 949806
  | .arrow, .arrow => 569086
  | .arrow, .back => -82706
  | .back, .blank => 1100463
  | .back, .arrow => 0
  | .back, .back => -422346

end Chc
