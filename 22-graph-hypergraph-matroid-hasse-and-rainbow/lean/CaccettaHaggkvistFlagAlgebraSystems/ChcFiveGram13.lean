import CaccettaHaggkvistFlagAlgebraSystems.ChcMarks

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Five

def r111_0 : Mark → Mark → Mark → ℤ
  | .blank, .blank, .blank => 29
  | .blank, .blank, .arrow => -133
  | .blank, .blank, .back => -60
  | .blank, .arrow, .blank => 65
  | .blank, .arrow, .arrow => 227
  | .blank, .arrow, .back => 16
  | .blank, .back, .blank => -17
  | .blank, .back, .arrow => 0
  | .blank, .back, .back => -41
  | .arrow, .blank, .blank => -13
  | .arrow, .blank, .arrow => -112
  | .arrow, .blank, .back => -79
  | .arrow, .arrow, .blank => -17
  | .arrow, .arrow, .arrow => -29
  | .arrow, .arrow, .back => 2
  | .arrow, .back, .blank => 81
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 87
  | .back, .blank, .blank => 24
  | .back, .blank, .arrow => 0
  | .back, .blank, .back => 55
  | .back, .arrow, .blank => 0
  | .back, .arrow, .arrow => 0
  | .back, .arrow, .back => 0
  | .back, .back, .blank => -25
  | .back, .back, .arrow => 0
  | .back, .back, .back => 22

def r111_1 : Mark → Mark → Mark → ℤ
  | .blank, .blank, .blank => -18
  | .blank, .blank, .arrow => 59
  | .blank, .blank, .back => -219
  | .blank, .arrow, .blank => -6
  | .blank, .arrow, .arrow => -51
  | .blank, .arrow, .back => -13
  | .blank, .back, .blank => 3
  | .blank, .back, .arrow => 0
  | .blank, .back, .back => 22
  | .arrow, .blank, .blank => -48
  | .arrow, .blank, .arrow => 191
  | .arrow, .blank, .back => -67
  | .arrow, .arrow, .blank => -27
  | .arrow, .arrow, .arrow => -5
  | .arrow, .arrow, .back => 82
  | .arrow, .back, .blank => 114
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 41
  | .back, .blank, .blank => 275
  | .back, .blank, .arrow => 0
  | .back, .blank, .back => 54
  | .back, .arrow, .blank => 0
  | .back, .arrow, .arrow => 0
  | .back, .arrow, .back => 0
  | .back, .back, .blank => -19
  | .back, .back, .arrow => 0
  | .back, .back, .back => 9

def r111_2 : Mark → Mark → Mark → ℤ
  | .blank, .blank, .blank => -584591
  | .blank, .blank, .arrow => 48694
  | .blank, .blank, .back => 1243327
  | .blank, .arrow, .blank => 664469
  | .blank, .arrow, .arrow => -897572
  | .blank, .arrow, .back => 1559048
  | .blank, .back, .blank => 654209
  | .blank, .back, .arrow => 0
  | .blank, .back, .back => -36145
  | .arrow, .blank, .blank => -103596
  | .arrow, .blank, .arrow => -117211
  | .arrow, .blank, .back => -2154062
  | .arrow, .arrow, .blank => 355809
  | .arrow, .arrow, .arrow => -269867
  | .arrow, .arrow, .back => 1161269
  | .arrow, .back, .blank => -668122
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 682051
  | .back, .blank, .blank => 168702
  | .back, .blank, .arrow => 0
  | .back, .blank, .back => -90318
  | .back, .arrow, .blank => 0
  | .back, .arrow, .arrow => 0
  | .back, .arrow, .back => 0
  | .back, .back, .blank => -1269675
  | .back, .back, .arrow => 0
  | .back, .back, .back => 811441

def r111_3 : Mark → Mark → Mark → ℤ
  | .blank, .blank, .blank => 207453
  | .blank, .blank, .arrow => 827613
  | .blank, .blank, .back => 1308669
  | .blank, .arrow, .blank => -593610
  | .blank, .arrow, .arrow => 323572
  | .blank, .arrow, .back => -2301185
  | .blank, .back, .blank => 1651573
  | .blank, .back, .arrow => 0
  | .blank, .back, .back => 226275
  | .arrow, .blank, .blank => -474223
  | .arrow, .blank, .arrow => 491918
  | .arrow, .blank, .back => -1390528
  | .arrow, .arrow, .blank => -1403088
  | .arrow, .arrow, .arrow => -137421
  | .arrow, .arrow, .back => -701826
  | .arrow, .back, .blank => -132543
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 94874
  | .back, .blank, .blank => -397428
  | .back, .blank, .arrow => 0
  | .back, .blank, .back => 2625331
  | .back, .arrow, .blank => 0
  | .back, .arrow, .arrow => 0
  | .back, .arrow, .back => 0
  | .back, .back, .blank => -110642
  | .back, .back, .arrow => 0
  | .back, .back, .back => -55557

def r111_4 : Mark → Mark → Mark → ℤ
  | .blank, .blank, .blank => -340774
  | .blank, .blank, .arrow => -2730537
  | .blank, .blank, .back => 428682
  | .blank, .arrow, .blank => 604593
  | .blank, .arrow, .arrow => -1526831
  | .blank, .arrow, .back => -753132
  | .blank, .back, .blank => -640069
  | .blank, .back, .arrow => 0
  | .blank, .back, .back => 1646622
  | .arrow, .blank, .blank => -1665566
  | .arrow, .blank, .arrow => 502714
  | .arrow, .blank, .back => 2232428
  | .arrow, .arrow, .blank => 893147
  | .arrow, .arrow, .arrow => -161254
  | .arrow, .arrow, .back => 2130411
  | .arrow, .back, .blank => -427500
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 2258626
  | .back, .blank, .blank => -748379
  | .back, .blank, .arrow => 0
  | .back, .blank, .back => 2242744
  | .back, .arrow, .blank => 0
  | .back, .arrow, .arrow => 0
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 574689
  | .back, .back, .arrow => 0
  | .back, .back, .back => 459976

def r111_5 : Mark → Mark → Mark → ℤ
  | .blank, .blank, .blank => -1025864
  | .blank, .blank, .arrow => 816144
  | .blank, .blank, .back => -2542853
  | .blank, .arrow, .blank => 1428496
  | .blank, .arrow, .arrow => 2827456
  | .blank, .arrow, .back => -225171
  | .blank, .back, .blank => -2113202
  | .blank, .back, .arrow => 0
  | .blank, .back, .back => 422915
  | .arrow, .blank, .blank => -1616234
  | .arrow, .blank, .arrow => 4275924
  | .arrow, .blank, .back => -1433351
  | .arrow, .arrow, .blank => -276671
  | .arrow, .arrow, .arrow => 204766
  | .arrow, .arrow, .back => -519421
  | .arrow, .back, .blank => -4485900
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 452885
  | .back, .blank, .blank => -3336989
  | .back, .blank, .arrow => 0
  | .back, .blank, .back => -715449
  | .back, .arrow, .blank => 0
  | .back, .arrow, .arrow => 0
  | .back, .arrow, .back => 0
  | .back, .back, .blank => -372808
  | .back, .back, .arrow => 0
  | .back, .back, .back => 716873

end Chc.Five
