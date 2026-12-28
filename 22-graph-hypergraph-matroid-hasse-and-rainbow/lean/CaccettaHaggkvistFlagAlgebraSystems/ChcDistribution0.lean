import CaccettaHaggkvistFlagAlgebraSystems.ChcProfile

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

namespace Four

def w000 : Mark → Mark → Mark → ℤ
  | .blank, .blank, .blank => 76751542580673582336
  | .blank, .blank, .arrow => 60013991231936
  | .blank, .blank, .back => 60013991231936
  | .blank, .arrow, .blank => 60013991231936
  | .blank, .arrow, .arrow => 13337932894271183200
  | .blank, .arrow, .back => 37579361568829599816
  | .blank, .back, .blank => 60013991231936
  | .blank, .back, .arrow => 37579361568829599816
  | .blank, .back, .back => 15888989291094566056
  | .arrow, .blank, .blank => 60013991231936
  | .arrow, .blank, .arrow => 37579361568829599816
  | .arrow, .blank, .back => 13337932894271183200
  | .arrow, .arrow, .blank => 15888989291094566056
  | .arrow, .arrow, .arrow => 193648600365678324000
  | .arrow, .arrow, .back => 193648600365678324000
  | .arrow, .back, .blank => 37579361568829599816
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 193648600365678324000
  | .back, .blank, .blank => 60013991231936
  | .back, .blank, .arrow => 15888989291094566056
  | .back, .blank, .back => 37579361568829599816
  | .back, .arrow, .blank => 37579361568829599816
  | .back, .arrow, .arrow => 193648600365678324000
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 13337932894271183200
  | .back, .back, .arrow => 193648600365678324000
  | .back, .back, .back => 193648600365678324000

def w001 : Mark → Mark → Mark → ℤ
  | .blank, .blank, .blank => 60013991231936
  | .blank, .blank, .arrow => 13337932894271183200
  | .blank, .blank, .back => 37579361568829599816
  | .blank, .arrow, .blank => 13337932894271183200
  | .blank, .arrow, .arrow => 5848649591425272960
  | .blank, .arrow, .back => 32067341875462516960
  | .blank, .back, .blank => 37579361568829599816
  | .blank, .back, .arrow => 32067341875462516960
  | .blank, .back, .back => 32681671058135119206
  | .arrow, .blank, .blank => 230557754455758968296
  | .arrow, .blank, .arrow => 1259623526592732800
  | .arrow, .blank, .back => 1259623526592732800
  | .arrow, .arrow, .blank => 20721745093760
  | .arrow, .arrow, .arrow => 20029450770400
  | .arrow, .arrow, .back => 19878407957600
  | .arrow, .back, .blank => 170698684926740105446
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 365906170544010946400
  | .back, .blank, .blank => 230557754455758968296
  | .back, .blank, .arrow => 20721745093760
  | .back, .blank, .back => 170698684926740105446
  | .back, .arrow, .blank => 1259623526592732800
  | .back, .arrow, .arrow => 20029450770400
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 1259623526592732800
  | .back, .back, .arrow => 19878407957600
  | .back, .back, .back => 365906170544010946400

def w002 : Mark → Mark → Mark → ℤ
  | .blank, .blank, .blank => 60013991231936
  | .blank, .blank, .arrow => 37579361568829599816
  | .blank, .blank, .back => 15888989291094566056
  | .blank, .arrow, .blank => 37579361568829599816
  | .blank, .arrow, .arrow => 32067341875462516960
  | .blank, .arrow, .back => 32681671058135119206
  | .blank, .back, .blank => 15888989291094566056
  | .blank, .back, .arrow => 32681671058135119206
  | .blank, .back, .back => 953804823552397926
  | .arrow, .blank, .blank => 230557754455758968296
  | .arrow, .blank, .arrow => 170698684926740105446
  | .arrow, .blank, .back => 20721745093760
  | .arrow, .arrow, .blank => 19888334537766
  | .arrow, .arrow, .arrow => 366495627192007775040
  | .arrow, .arrow, .back => 19876901958880
  | .arrow, .back, .blank => 19888334537766
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 1443295157569762720
  | .back, .blank, .blank => 230557754455758968296
  | .back, .blank, .arrow => 19888334537766
  | .back, .blank, .back => 19888334537766
  | .back, .arrow, .blank => 170698684926740105446
  | .back, .arrow, .arrow => 366495627192007775040
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 20721745093760
  | .back, .back, .arrow => 19876901958880
  | .back, .back, .back => 1443295157569762720

def w010 : Mark → Mark → Mark → ℤ
  | .blank, .blank, .blank => 60013991231936
  | .blank, .blank, .arrow => 37579361568829599816
  | .blank, .blank, .back => 13337932894271183200
  | .blank, .arrow, .blank => 230557754455758968296
  | .blank, .arrow, .arrow => 1259623526592732800
  | .blank, .arrow, .back => 1259623526592732800
  | .blank, .back, .blank => 230557754455758968296
  | .blank, .back, .arrow => 170698684926740105446
  | .blank, .back, .back => 20721745093760
  | .arrow, .blank, .blank => 13337932894271183200
  | .arrow, .blank, .arrow => 32067341875462516960
  | .arrow, .blank, .back => 5848649591425272960
  | .arrow, .arrow, .blank => 20721745093760
  | .arrow, .arrow, .arrow => 19878407957600
  | .arrow, .arrow, .back => 20029450770400
  | .arrow, .back, .blank => 1259623526592732800
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 20029450770400
  | .back, .blank, .blank => 37579361568829599816
  | .back, .blank, .arrow => 32681671058135119206
  | .back, .blank, .back => 32067341875462516960
  | .back, .arrow, .blank => 170698684926740105446
  | .back, .arrow, .arrow => 365906170544010946400
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 1259623526592732800
  | .back, .back, .arrow => 365906170544010946400
  | .back, .back, .back => 19878407957600

def w011 : Mark → Mark → Mark → ℤ
  | .blank, .blank, .blank => 15888989291094566056
  | .blank, .blank, .arrow => 193648600365678324000
  | .blank, .blank, .back => 193648600365678324000
  | .blank, .arrow, .blank => 20721745093760
  | .blank, .arrow, .arrow => 20029450770400
  | .blank, .arrow, .back => 19878407957600
  | .blank, .back, .blank => 19888334537766
  | .blank, .back, .arrow => 366495627192007775040
  | .blank, .back, .back => 19876901958880
  | .arrow, .blank, .blank => 20721745093760
  | .arrow, .blank, .arrow => 19878407957600
  | .arrow, .blank, .back => 20029450770400
  | .arrow, .arrow, .blank => 4436000573800392320
  | .arrow, .arrow, .arrow => 27179275287355986880
  | .arrow, .arrow, .back => 27179275287355986880
  | .arrow, .back, .blank => 19889171419040
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 452025252346812160
  | .back, .blank, .blank => 19888334537766
  | .back, .blank, .arrow => 19876901958880
  | .back, .blank, .back => 366495627192007775040
  | .back, .arrow, .blank => 19889171419040
  | .back, .arrow, .arrow => 452025252346812160
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 32057851148179982400
  | .back, .back, .arrow => 365940494028463297760
  | .back, .back, .back => 365940494028463297760

def w012 : Mark → Mark → Mark → ℤ
  | .blank, .blank, .blank => 37579361568829599816
  | .blank, .blank, .arrow => 0
  | .blank, .blank, .back => 193648600365678324000
  | .blank, .arrow, .blank => 170698684926740105446
  | .blank, .arrow, .arrow => 0
  | .blank, .arrow, .back => 365906170544010946400
  | .blank, .back, .blank => 19888334537766
  | .blank, .back, .arrow => 0
  | .blank, .back, .back => 1443295157569762720
  | .arrow, .blank, .blank => 1259623526592732800
  | .arrow, .blank, .arrow => 0
  | .arrow, .blank, .back => 20029450770400
  | .arrow, .arrow, .blank => 19889171419040
  | .arrow, .arrow, .arrow => 0
  | .arrow, .arrow, .back => 452025252346812160
  | .arrow, .back, .blank => 32057851148179982400
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 25679782963081566080
  | .back, .blank, .blank => 170698684926740105446
  | .back, .blank, .arrow => 0
  | .back, .blank, .back => 366495627192007775040
  | .back, .arrow, .blank => 593829650691599797760
  | .back, .arrow, .arrow => 0
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 19889171419040
  | .back, .back, .arrow => 0
  | .back, .back, .back => 19900931497280

def w020 : Mark → Mark → Mark → ℤ
  | .blank, .blank, .blank => 60013991231936
  | .blank, .blank, .arrow => 15888989291094566056
  | .blank, .blank, .back => 37579361568829599816
  | .blank, .arrow, .blank => 230557754455758968296
  | .blank, .arrow, .arrow => 20721745093760
  | .blank, .arrow, .back => 170698684926740105446
  | .blank, .back, .blank => 230557754455758968296
  | .blank, .back, .arrow => 19888334537766
  | .blank, .back, .back => 19888334537766
  | .arrow, .blank, .blank => 37579361568829599816
  | .arrow, .blank, .arrow => 32681671058135119206
  | .arrow, .blank, .back => 32067341875462516960
  | .arrow, .arrow, .blank => 19888334537766
  | .arrow, .arrow, .arrow => 19876901958880
  | .arrow, .arrow, .back => 366495627192007775040
  | .arrow, .back, .blank => 170698684926740105446
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 366495627192007775040
  | .back, .blank, .blank => 15888989291094566056
  | .back, .blank, .arrow => 953804823552397926
  | .back, .blank, .back => 32681671058135119206
  | .back, .arrow, .blank => 19888334537766
  | .back, .arrow, .arrow => 1443295157569762720
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 20721745093760
  | .back, .back, .arrow => 1443295157569762720
  | .back, .back, .back => 19876901958880

def w021 : Mark → Mark → Mark → ℤ
  | .blank, .blank, .blank => 37579361568829599816
  | .blank, .blank, .arrow => 193648600365678324000
  | .blank, .blank, .back => 0
  | .blank, .arrow, .blank => 1259623526592732800
  | .blank, .arrow, .arrow => 20029450770400
  | .blank, .arrow, .back => 0
  | .blank, .back, .blank => 170698684926740105446
  | .blank, .back, .arrow => 366495627192007775040
  | .blank, .back, .back => 0
  | .arrow, .blank, .blank => 170698684926740105446
  | .arrow, .blank, .arrow => 365906170544010946400
  | .arrow, .blank, .back => 0
  | .arrow, .arrow, .blank => 19889171419040
  | .arrow, .arrow, .arrow => 452025252346812160
  | .arrow, .arrow, .back => 0
  | .arrow, .back, .blank => 593829650691599797760
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 0
  | .back, .blank, .blank => 19888334537766
  | .back, .blank, .arrow => 1443295157569762720
  | .back, .blank, .back => 0
  | .back, .arrow, .blank => 32057851148179982400
  | .back, .arrow, .arrow => 25679782963081566080
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 19889171419040
  | .back, .back, .arrow => 19900931497280
  | .back, .back, .back => 0

def w022 : Mark → Mark → Mark → ℤ
  | .blank, .blank, .blank => 13337932894271183200
  | .blank, .blank, .arrow => 193648600365678324000
  | .blank, .blank, .back => 193648600365678324000
  | .blank, .arrow, .blank => 1259623526592732800
  | .blank, .arrow, .arrow => 19878407957600
  | .blank, .arrow, .back => 365906170544010946400
  | .blank, .back, .blank => 20721745093760
  | .blank, .back, .arrow => 19876901958880
  | .blank, .back, .back => 1443295157569762720
  | .arrow, .blank, .blank => 1259623526592732800
  | .arrow, .blank, .arrow => 365906170544010946400
  | .arrow, .blank, .back => 19878407957600
  | .arrow, .arrow, .blank => 32057851148179982400
  | .arrow, .arrow, .arrow => 365940494028463297760
  | .arrow, .arrow, .back => 365940494028463297760
  | .arrow, .back, .blank => 19889171419040
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 19900931497280
  | .back, .blank, .blank => 20721745093760
  | .back, .blank, .arrow => 1443295157569762720
  | .back, .blank, .back => 19876901958880
  | .back, .arrow, .blank => 19889171419040
  | .back, .arrow, .arrow => 19900931497280
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 4436000573800392320
  | .back, .back, .arrow => 26774180728492755840
  | .back, .back, .back => 26774180728492755840

end Four

end Chc
