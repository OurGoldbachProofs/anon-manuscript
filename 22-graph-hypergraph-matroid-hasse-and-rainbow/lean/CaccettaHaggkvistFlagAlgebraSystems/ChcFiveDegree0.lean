import CaccettaHaggkvistFlagAlgebraSystems.ChcMarks

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Five

def w000 : Mark → Mark → Mark → ℕ
  | .blank, .blank, .blank => 9497390732719
  | .blank, .blank, .arrow => 22270
  | .blank, .blank, .back => 22270
  | .blank, .arrow, .blank => 22270
  | .blank, .arrow, .arrow => 7475270029540
  | .blank, .arrow, .back => 2703263476665
  | .blank, .back, .blank => 22270
  | .blank, .back, .arrow => 2703263476682
  | .blank, .back, .back => 406388869662
  | .arrow, .blank, .blank => 22270
  | .arrow, .blank, .arrow => 2703263476665
  | .arrow, .blank, .back => 7475270029541
  | .arrow, .arrow, .blank => 406388869662
  | .arrow, .arrow, .arrow => 2554873906042
  | .arrow, .arrow, .back => 2554873906042
  | .arrow, .back, .blank => 2703263476674
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 2554873906042
  | .back, .blank, .blank => 22270
  | .back, .blank, .arrow => 406388869662
  | .back, .blank, .back => 2703263476672
  | .back, .arrow, .blank => 2703263476686
  | .back, .arrow, .arrow => 2554873906042
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 7475270029540
  | .back, .back, .arrow => 2554873906042
  | .back, .back, .back => 2554873906042

def w001 : Mark → Mark → Mark → ℕ
  | .blank, .blank, .blank => 1052
  | .blank, .blank, .arrow => 34947
  | .blank, .blank, .back => 1156893641558
  | .blank, .arrow, .blank => 34947
  | .blank, .arrow, .arrow => 2834719
  | .blank, .arrow, .back => 3058
  | .blank, .back, .blank => 1156893641559
  | .blank, .back, .arrow => 3058
  | .blank, .back, .back => 1324128006076
  | .arrow, .blank, .blank => 21437
  | .arrow, .blank, .arrow => 11952
  | .arrow, .blank, .back => 3364730254889
  | .arrow, .arrow, .blank => 501363466052
  | .arrow, .arrow, .arrow => 6604
  | .arrow, .arrow, .back => 20890
  | .arrow, .back, .blank => 3269
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 1193
  | .back, .blank, .blank => 21437
  | .back, .blank, .arrow => 501363466052
  | .back, .blank, .back => 3269
  | .back, .arrow, .blank => 11952
  | .back, .arrow, .arrow => 6604
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 3364730254889
  | .back, .back, .arrow => 20890
  | .back, .back, .back => 1193

def w002 : Mark → Mark → Mark → ℕ
  | .blank, .blank, .blank => 7968051527899
  | .blank, .blank, .arrow => 2505033116706
  | .blank, .blank, .back => 45194
  | .blank, .arrow, .blank => 2505033116726
  | .blank, .arrow, .arrow => 4092840101377
  | .blank, .arrow, .back => 2701564220194
  | .blank, .back, .blank => 45194
  | .blank, .back, .arrow => 2701564220181
  | .blank, .back, .back => 2624300314149
  | .arrow, .blank, .blank => 1412534427093
  | .arrow, .blank, .arrow => 658849014336
  | .arrow, .blank, .back => 9263059273616
  | .arrow, .arrow, .blank => 716684868593
  | .arrow, .arrow, .arrow => 4249
  | .arrow, .arrow, .back => 8320071635195
  | .arrow, .back, .blank => 172287
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 7556965919744
  | .back, .blank, .blank => 1412534427093
  | .back, .blank, .arrow => 716684868593
  | .back, .blank, .back => 172287
  | .back, .arrow, .blank => 658849014365
  | .back, .arrow, .arrow => 4249
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 9263059273616
  | .back, .back, .arrow => 8320071635195
  | .back, .back, .back => 7556965919744

def w010 : Mark → Mark → Mark → ℕ
  | .blank, .blank, .blank => 1052
  | .blank, .blank, .arrow => 1156893641555
  | .blank, .blank, .back => 34947
  | .blank, .arrow, .blank => 21437
  | .blank, .arrow, .arrow => 3364730254889
  | .blank, .arrow, .back => 11952
  | .blank, .back, .blank => 21437
  | .blank, .back, .arrow => 3269
  | .blank, .back, .back => 501363466052
  | .arrow, .blank, .blank => 34947
  | .arrow, .blank, .arrow => 3058
  | .arrow, .blank, .back => 2834719
  | .arrow, .arrow, .blank => 501363466052
  | .arrow, .arrow, .arrow => 20890
  | .arrow, .arrow, .back => 6604
  | .arrow, .back, .blank => 11952
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 6604
  | .back, .blank, .blank => 1156893641562
  | .back, .blank, .arrow => 1324128006078
  | .back, .blank, .back => 3058
  | .back, .arrow, .blank => 3269
  | .back, .arrow, .arrow => 1193
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 3364730254889
  | .back, .back, .arrow => 1193
  | .back, .back, .back => 20890

def w011 : Mark → Mark → Mark → ℕ
  | .blank, .blank, .blank => 3997512553963
  | .blank, .blank, .arrow => 1120
  | .blank, .blank, .back => 1120
  | .blank, .arrow, .blank => 2917
  | .blank, .arrow, .arrow => 49191
  | .blank, .arrow, .back => 1858
  | .blank, .back, .blank => 2818
  | .blank, .back, .arrow => 509
  | .blank, .back, .back => 2174546656719
  | .arrow, .blank, .blank => 2917
  | .arrow, .blank, .arrow => 1858
  | .arrow, .blank, .back => 49191
  | .arrow, .arrow, .blank => 10166
  | .arrow, .arrow, .arrow => 2833
  | .arrow, .arrow, .back => 2833
  | .arrow, .back, .blank => 4014
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 4759
  | .back, .blank, .blank => 2818
  | .back, .blank, .arrow => 2174546656719
  | .back, .blank, .back => 509
  | .back, .arrow, .blank => 4014
  | .back, .arrow, .arrow => 4759
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 1493
  | .back, .back, .arrow => 865
  | .back, .back, .back => 865

def w012 : Mark → Mark → Mark → ℕ
  | .blank, .blank, .blank => 1935407670123
  | .blank, .blank, .arrow => 0
  | .blank, .blank, .back => 1878
  | .blank, .arrow, .blank => 1051
  | .blank, .arrow, .arrow => 0
  | .blank, .arrow, .back => 1151
  | .blank, .back, .blank => 253240849802
  | .blank, .back, .arrow => 0
  | .blank, .back, .back => 124426
  | .arrow, .blank, .blank => 3839484825125
  | .arrow, .blank, .arrow => 0
  | .arrow, .blank, .back => 1421127975287
  | .arrow, .arrow, .blank => 6712662083079
  | .arrow, .arrow, .arrow => 0
  | .arrow, .arrow, .back => 5753070197729
  | .arrow, .back, .blank => 266154
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 66171
  | .back, .blank, .blank => 4910
  | .back, .blank, .arrow => 0
  | .back, .blank, .back => 1990512968917
  | .back, .arrow, .blank => 1710
  | .back, .arrow, .arrow => 0
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 4483591496152
  | .back, .back, .arrow => 0
  | .back, .back, .back => 3630374961088

def w020 : Mark → Mark → Mark → ℕ
  | .blank, .blank, .blank => 7968051527944
  | .blank, .blank, .arrow => 45194
  | .blank, .blank, .back => 2505033116708
  | .blank, .arrow, .blank => 1412534427093
  | .blank, .arrow, .arrow => 9263059273616
  | .blank, .arrow, .back => 658849014347
  | .blank, .back, .blank => 1412534427093
  | .blank, .back, .arrow => 172287
  | .blank, .back, .back => 716684868593
  | .arrow, .blank, .blank => 2505033116715
  | .arrow, .blank, .arrow => 2701564220199
  | .arrow, .blank, .back => 4092840101377
  | .arrow, .arrow, .blank => 716684868593
  | .arrow, .arrow, .arrow => 8320071635195
  | .arrow, .arrow, .back => 4249
  | .arrow, .back, .blank => 658849014331
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 4249
  | .back, .blank, .blank => 45194
  | .back, .blank, .arrow => 2624300314156
  | .back, .blank, .back => 2701564220175
  | .back, .arrow, .blank => 172287
  | .back, .arrow, .arrow => 7556965919744
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 9263059273616
  | .back, .back, .arrow => 7556965919744
  | .back, .back, .back => 8320071635195

def w021 : Mark → Mark → Mark → ℕ
  | .blank, .blank, .blank => 1935407670122
  | .blank, .blank, .arrow => 1878
  | .blank, .blank, .back => 0
  | .blank, .arrow, .blank => 3839484825125
  | .blank, .arrow, .arrow => 1421127975287
  | .blank, .arrow, .back => 0
  | .blank, .back, .blank => 4910
  | .blank, .back, .arrow => 1990512968917
  | .blank, .back, .back => 0
  | .arrow, .blank, .blank => 1051
  | .arrow, .blank, .arrow => 1151
  | .arrow, .blank, .back => 0
  | .arrow, .arrow, .blank => 6712662083079
  | .arrow, .arrow, .arrow => 5753070197729
  | .arrow, .arrow, .back => 0
  | .arrow, .back, .blank => 1710
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 0
  | .back, .blank, .blank => 253240849802
  | .back, .blank, .arrow => 124426
  | .back, .blank, .back => 0
  | .back, .arrow, .blank => 266154
  | .back, .arrow, .arrow => 66171
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 4483591496152
  | .back, .back, .arrow => 3630374961088
  | .back, .back, .back => 0

def w022 : Mark → Mark → Mark → ℕ
  | .blank, .blank, .blank => 6167
  | .blank, .blank, .arrow => 40631
  | .blank, .blank, .back => 40631
  | .blank, .arrow, .blank => 3244
  | .blank, .arrow, .arrow => 5374065452343
  | .blank, .arrow, .back => 5631744612726
  | .blank, .back, .blank => 2696782514784
  | .blank, .back, .arrow => 2049959175684
  | .blank, .back, .back => 10616168851679
  | .arrow, .blank, .blank => 3244
  | .arrow, .blank, .arrow => 5631744612726
  | .arrow, .blank, .back => 5374065452343
  | .arrow, .arrow, .blank => 9162855814133
  | .arrow, .arrow, .arrow => 1066264102770
  | .arrow, .arrow, .back => 1066264102770
  | .arrow, .back, .blank => 2704497773617
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 8271590177352
  | .back, .blank, .blank => 2696782514784
  | .back, .blank, .arrow => 10616168851679
  | .back, .blank, .back => 2049959175684
  | .back, .arrow, .blank => 2704497773617
  | .back, .arrow, .arrow => 8271590177352
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 12328524694420
  | .back, .back, .arrow => 4983478636450
  | .back, .back, .back => 4983478636450

end Chc.Five
