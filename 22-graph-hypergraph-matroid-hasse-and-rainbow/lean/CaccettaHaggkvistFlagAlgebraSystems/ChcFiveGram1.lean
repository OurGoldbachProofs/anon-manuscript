import CaccettaHaggkvistFlagAlgebraSystems.ChcMarks

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Five

def r001_0 : Mark → Mark → Mark → ℤ
  | .blank, .blank, .blank => 145173
  | .blank, .blank, .arrow => -344010
  | .blank, .blank, .back => -197685
  | .blank, .arrow, .blank => -294003
  | .blank, .arrow, .arrow => 65241
  | .blank, .arrow, .back => -471469
  | .blank, .back, .blank => 788391
  | .blank, .back, .arrow => 0
  | .blank, .back, .back => -262715
  | .arrow, .blank, .blank => 157030
  | .arrow, .blank, .arrow => -185824
  | .arrow, .blank, .back => 17023
  | .arrow, .arrow, .blank => 611918
  | .arrow, .arrow, .arrow => -14119
  | .arrow, .arrow, .back => -315505
  | .arrow, .back, .blank => 384484
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => -145041
  | .back, .blank, .blank => 115533
  | .back, .blank, .arrow => 87894
  | .back, .blank, .back => -44447
  | .back, .arrow, .blank => -299247
  | .back, .arrow, .arrow => 81242
  | .back, .arrow, .back => -693857
  | .back, .back, .blank => 702274
  | .back, .back, .arrow => 0
  | .back, .back, .back => -86093

def r001_1 : Mark → Mark → Mark → ℤ
  | .blank, .blank, .blank => -1917934
  | .blank, .blank, .arrow => 2781975
  | .blank, .blank, .back => 2136824
  | .blank, .arrow, .blank => 1144288
  | .blank, .arrow, .arrow => 460613
  | .blank, .arrow, .back => 199815
  | .blank, .back, .blank => -94702
  | .blank, .back, .arrow => 0
  | .blank, .back, .back => 660284
  | .arrow, .blank, .blank => -1695189
  | .arrow, .blank, .arrow => -1175055
  | .arrow, .blank, .back => -1596470
  | .arrow, .arrow, .blank => 1330731
  | .arrow, .arrow, .arrow => 1774153
  | .arrow, .arrow, .back => -3274301
  | .arrow, .back, .blank => 347439
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => -271275
  | .back, .blank, .blank => -445572
  | .back, .blank, .arrow => -767085
  | .back, .blank, .back => -32151
  | .back, .arrow, .blank => 653395
  | .back, .arrow, .arrow => 1146168
  | .back, .arrow, .back => 334759
  | .back, .back, .blank => 1185077
  | .back, .back, .arrow => 0
  | .back, .back, .back => -72852

def r001_2 : Mark → Mark → Mark → ℤ
  | .blank, .blank, .blank => 1079757
  | .blank, .blank, .arrow => 1995079
  | .blank, .blank, .back => 155089
  | .blank, .arrow, .blank => -2638929
  | .blank, .arrow, .arrow => -1200013
  | .blank, .arrow, .back => -772247
  | .blank, .back, .blank => -578023
  | .blank, .back, .arrow => 0
  | .blank, .back, .back => 1764938
  | .arrow, .blank, .blank => -767485
  | .arrow, .blank, .arrow => -1680785
  | .arrow, .blank, .back => 3174383
  | .arrow, .arrow, .blank => 419478
  | .arrow, .arrow, .arrow => -1950389
  | .arrow, .arrow, .back => -1261478
  | .arrow, .back, .blank => 2461417
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => -133318
  | .back, .blank, .blank => 1099028
  | .back, .blank, .arrow => -1582604
  | .back, .blank, .back => -1326195
  | .back, .arrow, .blank => -1208883
  | .back, .arrow, .arrow => -633496
  | .back, .arrow, .back => 1405246
  | .back, .back, .blank => -1062149
  | .back, .back, .arrow => 0
  | .back, .back, .back => 1300560

def r001_3 : Mark → Mark → Mark → ℤ
  | .blank, .blank, .blank => -1392780
  | .blank, .blank, .arrow => -1446949
  | .blank, .blank, .back => 1014257
  | .blank, .arrow, .blank => 1755737
  | .blank, .arrow, .arrow => -727898
  | .blank, .arrow, .back => 1199010
  | .blank, .back, .blank => 3557719
  | .blank, .back, .arrow => 0
  | .blank, .back, .back => 1566697
  | .arrow, .blank, .blank => -1073083
  | .arrow, .blank, .arrow => -3577388
  | .arrow, .blank, .back => 1012803
  | .arrow, .arrow, .blank => 291892
  | .arrow, .arrow, .arrow => -2122489
  | .arrow, .arrow, .back => 1263035
  | .arrow, .back, .blank => -539646
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 1199315
  | .back, .blank, .blank => -384782
  | .back, .blank, .arrow => -857073
  | .back, .blank, .back => 6212196
  | .back, .arrow, .blank => 857388
  | .back, .arrow, .arrow => -674404
  | .back, .arrow, .back => 360569
  | .back, .back, .blank => -85038
  | .back, .back, .arrow => 0
  | .back, .back, .back => 3302892

end Chc.Five
