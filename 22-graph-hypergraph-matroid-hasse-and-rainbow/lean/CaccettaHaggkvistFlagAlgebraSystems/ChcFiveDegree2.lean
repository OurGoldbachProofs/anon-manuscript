import CaccettaHaggkvistFlagAlgebraSystems.ChcMarks

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Five

def w200 : Mark → Mark → Mark → ℕ
  | .blank, .blank, .blank => 7968051527916
  | .blank, .blank, .arrow => 1412534427093
  | .blank, .blank, .back => 1412534427093
  | .blank, .arrow, .blank => 45194
  | .blank, .arrow, .arrow => 9263059273616
  | .blank, .arrow, .back => 172287
  | .blank, .back, .blank => 2505033116725
  | .blank, .back, .arrow => 658849014346
  | .blank, .back, .back => 716684868593
  | .arrow, .blank, .blank => 45194
  | .arrow, .blank, .arrow => 172287
  | .arrow, .blank, .back => 9263059273616
  | .arrow, .arrow, .blank => 2624300314155
  | .arrow, .arrow, .arrow => 7556965919744
  | .arrow, .arrow, .back => 7556965919744
  | .arrow, .back, .blank => 2701564220182
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 8320071635195
  | .back, .blank, .blank => 2505033116724
  | .back, .blank, .arrow => 716684868593
  | .back, .blank, .back => 658849014339
  | .back, .arrow, .blank => 2701564220188
  | .back, .arrow, .arrow => 8320071635195
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 4092840101377
  | .back, .back, .arrow => 4249
  | .back, .back, .back => 4249

def w201 : Mark → Mark → Mark → ℕ
  | .blank, .blank, .blank => 1935407670120
  | .blank, .blank, .arrow => 3839484825125
  | .blank, .blank, .back => 4910
  | .blank, .arrow, .blank => 1878
  | .blank, .arrow, .arrow => 1421127975287
  | .blank, .arrow, .back => 1990512968917
  | .blank, .back, .blank => 0
  | .blank, .back, .arrow => 0
  | .blank, .back, .back => 0
  | .arrow, .blank, .blank => 253240849802
  | .arrow, .blank, .arrow => 266154
  | .arrow, .blank, .back => 4483591496152
  | .arrow, .arrow, .blank => 124426
  | .arrow, .arrow, .arrow => 66171
  | .arrow, .arrow, .back => 3630374961088
  | .arrow, .back, .blank => 0
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 0
  | .back, .blank, .blank => 1051
  | .back, .blank, .arrow => 6712662083079
  | .back, .blank, .back => 1710
  | .back, .arrow, .blank => 1151
  | .back, .arrow, .arrow => 5753070197729
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 0
  | .back, .back, .arrow => 0
  | .back, .back, .back => 0

def w202 : Mark → Mark → Mark → ℕ
  | .blank, .blank, .blank => 6167
  | .blank, .blank, .arrow => 3244
  | .blank, .blank, .back => 2696782514784
  | .blank, .arrow, .blank => 40631
  | .blank, .arrow, .arrow => 5374065452343
  | .blank, .arrow, .back => 2049959175684
  | .blank, .back, .blank => 40631
  | .blank, .back, .arrow => 5631744612726
  | .blank, .back, .back => 10616168851679
  | .arrow, .blank, .blank => 2696782514784
  | .arrow, .blank, .arrow => 2704497773617
  | .arrow, .blank, .back => 12328524694439
  | .arrow, .arrow, .blank => 10616168851679
  | .arrow, .arrow, .arrow => 8271590177352
  | .arrow, .arrow, .back => 4983478636450
  | .arrow, .back, .blank => 2049959175684
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 4983478636450
  | .back, .blank, .blank => 3244
  | .back, .blank, .arrow => 9162855814094
  | .back, .blank, .back => 2704497773617
  | .back, .arrow, .blank => 5631744612726
  | .back, .arrow, .arrow => 1066264102770
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 5374065452343
  | .back, .back, .arrow => 1066264102770
  | .back, .back, .back => 8271590177352

def w210 : Mark → Mark → Mark → ℕ
  | .blank, .blank, .blank => 1935407670122
  | .blank, .blank, .arrow => 4910
  | .blank, .blank, .back => 3839484825125
  | .blank, .arrow, .blank => 253240849802
  | .blank, .arrow, .arrow => 4483591496152
  | .blank, .arrow, .back => 266154
  | .blank, .back, .blank => 1051
  | .blank, .back, .arrow => 1710
  | .blank, .back, .back => 6712662083079
  | .arrow, .blank, .blank => 1878
  | .arrow, .blank, .arrow => 1990512968917
  | .arrow, .blank, .back => 1421127975287
  | .arrow, .arrow, .blank => 124426
  | .arrow, .arrow, .arrow => 3630374961088
  | .arrow, .arrow, .back => 66171
  | .arrow, .back, .blank => 1151
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 5753070197729
  | .back, .blank, .blank => 0
  | .back, .blank, .arrow => 0
  | .back, .blank, .back => 0
  | .back, .arrow, .blank => 0
  | .back, .arrow, .arrow => 0
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 0
  | .back, .back, .arrow => 0
  | .back, .back, .back => 0

def w211 : Mark → Mark → Mark → ℕ
  | .blank, .blank, .blank => 6037845804286
  | .blank, .blank, .arrow => 2477
  | .blank, .blank, .back => 2477
  | .blank, .arrow, .blank => 4455062012423
  | .blank, .arrow, .arrow => 10612
  | .blank, .arrow, .back => 712
  | .blank, .back, .blank => 0
  | .blank, .back, .arrow => 0
  | .blank, .back, .back => 0
  | .arrow, .blank, .blank => 4455062012423
  | .arrow, .blank, .arrow => 712
  | .arrow, .blank, .back => 10612
  | .arrow, .arrow, .blank => 8597282698555
  | .arrow, .arrow, .arrow => 1226
  | .arrow, .arrow, .back => 1226
  | .arrow, .back, .blank => 0
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 0
  | .back, .blank, .blank => 0
  | .back, .blank, .arrow => 0
  | .back, .blank, .back => 0
  | .back, .arrow, .blank => 0
  | .back, .arrow, .arrow => 0
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 0
  | .back, .back, .arrow => 0
  | .back, .back, .back => 0

def w212 : Mark → Mark → Mark → ℕ
  | .blank, .blank, .blank => 2619857309160
  | .blank, .blank, .arrow => 0
  | .blank, .blank, .back => 2878
  | .blank, .arrow, .blank => 101087
  | .blank, .arrow, .arrow => 0
  | .blank, .arrow, .back => 3822309399014
  | .blank, .back, .blank => 101087
  | .blank, .back, .arrow => 0
  | .blank, .back, .back => 3982420254219
  | .arrow, .blank, .blank => 2878
  | .arrow, .blank, .arrow => 0
  | .arrow, .blank, .back => 1709
  | .arrow, .arrow, .blank => 3982420254219
  | .arrow, .arrow, .arrow => 0
  | .arrow, .arrow, .back => 4086
  | .arrow, .back, .blank => 3822309399014
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 4086
  | .back, .blank, .blank => 0
  | .back, .blank, .arrow => 0
  | .back, .blank, .back => 0
  | .back, .arrow, .blank => 0
  | .back, .arrow, .arrow => 0
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 0
  | .back, .back, .arrow => 0
  | .back, .back, .back => 0

def w220 : Mark → Mark → Mark → ℕ
  | .blank, .blank, .blank => 6167
  | .blank, .blank, .arrow => 2696782514784
  | .blank, .blank, .back => 3244
  | .blank, .arrow, .blank => 2696782514784
  | .blank, .arrow, .arrow => 12328524694423
  | .blank, .arrow, .back => 2704497773617
  | .blank, .back, .blank => 3244
  | .blank, .back, .arrow => 2704497773617
  | .blank, .back, .back => 9162855814090
  | .arrow, .blank, .blank => 40631
  | .arrow, .blank, .arrow => 2049959175684
  | .arrow, .blank, .back => 5374065452343
  | .arrow, .arrow, .blank => 10616168851679
  | .arrow, .arrow, .arrow => 4983478636450
  | .arrow, .arrow, .back => 8271590177352
  | .arrow, .back, .blank => 5631744612726
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 1066264102770
  | .back, .blank, .blank => 40631
  | .back, .blank, .arrow => 10616168851679
  | .back, .blank, .back => 5631744612726
  | .back, .arrow, .blank => 2049959175684
  | .back, .arrow, .arrow => 4983478636450
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 5374065452343
  | .back, .back, .arrow => 8271590177352
  | .back, .back, .back => 1066264102770

def w221 : Mark → Mark → Mark → ℕ
  | .blank, .blank, .blank => 2619857309160
  | .blank, .blank, .arrow => 2878
  | .blank, .blank, .back => 0
  | .blank, .arrow, .blank => 2878
  | .blank, .arrow, .arrow => 1709
  | .blank, .arrow, .back => 0
  | .blank, .back, .blank => 0
  | .blank, .back, .arrow => 0
  | .blank, .back, .back => 0
  | .arrow, .blank, .blank => 101087
  | .arrow, .blank, .arrow => 3822309399014
  | .arrow, .blank, .back => 0
  | .arrow, .arrow, .blank => 3982420254219
  | .arrow, .arrow, .arrow => 4086
  | .arrow, .arrow, .back => 0
  | .arrow, .back, .blank => 0
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 0
  | .back, .blank, .blank => 101087
  | .back, .blank, .arrow => 3982420254219
  | .back, .blank, .back => 0
  | .back, .arrow, .blank => 3822309399014
  | .back, .arrow, .arrow => 4086
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 0
  | .back, .back, .arrow => 0
  | .back, .back, .back => 0

def w222 : Mark → Mark → Mark → ℕ
  | .blank, .blank, .blank => 6685336841057
  | .blank, .blank, .arrow => 917099335525
  | .blank, .blank, .back => 917099335525
  | .blank, .arrow, .blank => 917099335525
  | .blank, .arrow, .arrow => 1762426963949
  | .blank, .arrow, .back => 18072
  | .blank, .back, .blank => 917099335525
  | .blank, .back, .arrow => 18072
  | .blank, .back, .back => 8112638914188
  | .arrow, .blank, .blank => 917099335525
  | .arrow, .blank, .arrow => 18072
  | .arrow, .blank, .back => 1762426963949
  | .arrow, .arrow, .blank => 8112638914188
  | .arrow, .arrow, .arrow => 2076467141501
  | .arrow, .arrow, .back => 2076467141501
  | .arrow, .back, .blank => 18072
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 2076467141501
  | .back, .blank, .blank => 917099335525
  | .back, .blank, .arrow => 8112638914188
  | .back, .blank, .back => 18072
  | .back, .arrow, .blank => 18072
  | .back, .arrow, .arrow => 2076467141501
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 1762426963949
  | .back, .back, .arrow => 2076467141501
  | .back, .back, .back => 2076467141501

end Chc.Five
