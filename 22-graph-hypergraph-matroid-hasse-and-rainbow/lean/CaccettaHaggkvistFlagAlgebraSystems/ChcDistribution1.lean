import CaccettaHaggkvistFlagAlgebraSystems.ChcProfile

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

namespace Four

def w100 : Mark → Mark → Mark → ℤ
  | .blank, .blank, .blank => 60013991231936
  | .blank, .blank, .arrow => 230557754455758968296
  | .blank, .blank, .back => 230557754455758968296
  | .blank, .arrow, .blank => 37579361568829599816
  | .blank, .arrow, .arrow => 1259623526592732800
  | .blank, .arrow, .back => 170698684926740105446
  | .blank, .back, .blank => 13337932894271183200
  | .blank, .back, .arrow => 1259623526592732800
  | .blank, .back, .back => 20721745093760
  | .arrow, .blank, .blank => 37579361568829599816
  | .arrow, .blank, .arrow => 170698684926740105446
  | .arrow, .blank, .back => 1259623526592732800
  | .arrow, .arrow, .blank => 32681671058135119206
  | .arrow, .arrow, .arrow => 365906170544010946400
  | .arrow, .arrow, .back => 365906170544010946400
  | .arrow, .back, .blank => 32067341875462516960
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 19878407957600
  | .back, .blank, .blank => 13337932894271183200
  | .back, .blank, .arrow => 20721745093760
  | .back, .blank, .back => 1259623526592732800
  | .back, .arrow, .blank => 32067341875462516960
  | .back, .arrow, .arrow => 19878407957600
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 5848649591425272960
  | .back, .back, .arrow => 20029450770400
  | .back, .back, .back => 20029450770400

def w101 : Mark → Mark → Mark → ℤ
  | .blank, .blank, .blank => 15888989291094566056
  | .blank, .blank, .arrow => 20721745093760
  | .blank, .blank, .back => 19888334537766
  | .blank, .arrow, .blank => 193648600365678324000
  | .blank, .arrow, .arrow => 20029450770400
  | .blank, .arrow, .back => 366495627192007775040
  | .blank, .back, .blank => 193648600365678324000
  | .blank, .back, .arrow => 19878407957600
  | .blank, .back, .back => 19876901958880
  | .arrow, .blank, .blank => 19888334537766
  | .arrow, .blank, .arrow => 19889171419040
  | .arrow, .blank, .back => 32057851148179982400
  | .arrow, .arrow, .blank => 19876901958880
  | .arrow, .arrow, .arrow => 452025252346812160
  | .arrow, .arrow, .back => 365940494028463297760
  | .arrow, .back, .blank => 366495627192007775040
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 365940494028463297760
  | .back, .blank, .blank => 20721745093760
  | .back, .blank, .arrow => 4436000573800392320
  | .back, .blank, .back => 19889171419040
  | .back, .arrow, .blank => 19878407957600
  | .back, .arrow, .arrow => 27179275287355986880
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 20029450770400
  | .back, .back, .arrow => 27179275287355986880
  | .back, .back, .back => 452025252346812160

def w102 : Mark → Mark → Mark → ℤ
  | .blank, .blank, .blank => 37579361568829599816
  | .blank, .blank, .arrow => 170698684926740105446
  | .blank, .blank, .back => 19888334537766
  | .blank, .arrow, .blank => 0
  | .blank, .arrow, .arrow => 0
  | .blank, .arrow, .back => 0
  | .blank, .back, .blank => 193648600365678324000
  | .blank, .back, .arrow => 365906170544010946400
  | .blank, .back, .back => 1443295157569762720
  | .arrow, .blank, .blank => 170698684926740105446
  | .arrow, .blank, .arrow => 593829650691599797760
  | .arrow, .blank, .back => 19889171419040
  | .arrow, .arrow, .blank => 0
  | .arrow, .arrow, .arrow => 0
  | .arrow, .arrow, .back => 0
  | .arrow, .back, .blank => 366495627192007775040
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 19900931497280
  | .back, .blank, .blank => 1259623526592732800
  | .back, .blank, .arrow => 19889171419040
  | .back, .blank, .back => 32057851148179982400
  | .back, .arrow, .blank => 0
  | .back, .arrow, .arrow => 0
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 20029450770400
  | .back, .back, .arrow => 452025252346812160
  | .back, .back, .back => 25679782963081566080

def w110 : Mark → Mark → Mark → ℤ
  | .blank, .blank, .blank => 15888989291094566056
  | .blank, .blank, .arrow => 19888334537766
  | .blank, .blank, .back => 20721745093760
  | .blank, .arrow, .blank => 19888334537766
  | .blank, .arrow, .arrow => 32057851148179982400
  | .blank, .arrow, .back => 19889171419040
  | .blank, .back, .blank => 20721745093760
  | .blank, .back, .arrow => 19889171419040
  | .blank, .back, .back => 4436000573800392320
  | .arrow, .blank, .blank => 193648600365678324000
  | .arrow, .blank, .arrow => 366495627192007775040
  | .arrow, .blank, .back => 20029450770400
  | .arrow, .arrow, .blank => 19876901958880
  | .arrow, .arrow, .arrow => 365940494028463297760
  | .arrow, .arrow, .back => 452025252346812160
  | .arrow, .back, .blank => 19878407957600
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 27179275287355986880
  | .back, .blank, .blank => 193648600365678324000
  | .back, .blank, .arrow => 19876901958880
  | .back, .blank, .back => 19878407957600
  | .back, .arrow, .blank => 366495627192007775040
  | .back, .arrow, .arrow => 365940494028463297760
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 20029450770400
  | .back, .back, .arrow => 452025252346812160
  | .back, .back, .back => 27179275287355986880

def w111 : Mark → Mark → Mark → ℤ
  | .blank, .blank, .blank => 953804823552397926
  | .blank, .blank, .arrow => 1443295157569762720
  | .blank, .blank, .back => 1443295157569762720
  | .blank, .arrow, .blank => 1443295157569762720
  | .blank, .arrow, .arrow => 25679782963081566080
  | .blank, .arrow, .back => 19900931497280
  | .blank, .back, .blank => 1443295157569762720
  | .blank, .back, .arrow => 19900931497280
  | .blank, .back, .back => 26774180728492755840
  | .arrow, .blank, .blank => 1443295157569762720
  | .arrow, .blank, .arrow => 19900931497280
  | .arrow, .blank, .back => 25679782963081566080
  | .arrow, .arrow, .blank => 26774180728492755840
  | .arrow, .arrow, .arrow => 339269421235197745440
  | .arrow, .arrow, .back => 339269421235197745440
  | .arrow, .back, .blank => 19900931497280
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 339269421235197745440
  | .back, .blank, .blank => 1443295157569762720
  | .back, .blank, .arrow => 26774180728492755840
  | .back, .blank, .back => 19900931497280
  | .back, .arrow, .blank => 19900931497280
  | .back, .arrow, .arrow => 339269421235197745440
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 25679782963081566080
  | .back, .back, .arrow => 339269421235197745440
  | .back, .back, .back => 339269421235197745440

def w112 : Mark → Mark → Mark → ℤ
  | .blank, .blank, .blank => 32681671058135119206
  | .blank, .blank, .arrow => 0
  | .blank, .blank, .back => 19876901958880
  | .blank, .arrow, .blank => 0
  | .blank, .arrow, .arrow => 0
  | .blank, .arrow, .back => 0
  | .blank, .back, .blank => 19876901958880
  | .blank, .back, .arrow => 0
  | .blank, .back, .back => 26774180728492755840
  | .arrow, .blank, .blank => 365906170544010946400
  | .arrow, .blank, .arrow => 0
  | .arrow, .blank, .back => 452025252346812160
  | .arrow, .arrow, .blank => 0
  | .arrow, .arrow, .arrow => 0
  | .arrow, .arrow, .back => 0
  | .arrow, .back, .blank => 365940494028463297760
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 339269421235197745440
  | .back, .blank, .blank => 365906170544010946400
  | .back, .blank, .arrow => 0
  | .back, .blank, .back => 365940494028463297760
  | .back, .arrow, .blank => 0
  | .back, .arrow, .arrow => 0
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 452025252346812160
  | .back, .back, .arrow => 0
  | .back, .back, .back => 339269421235197745440

def w120 : Mark → Mark → Mark → ℤ
  | .blank, .blank, .blank => 37579361568829599816
  | .blank, .blank, .arrow => 19888334537766
  | .blank, .blank, .back => 170698684926740105446
  | .blank, .arrow, .blank => 170698684926740105446
  | .blank, .arrow, .arrow => 19889171419040
  | .blank, .arrow, .back => 593829650691599797760
  | .blank, .back, .blank => 1259623526592732800
  | .blank, .back, .arrow => 32057851148179982400
  | .blank, .back, .back => 19889171419040
  | .arrow, .blank, .blank => 0
  | .arrow, .blank, .arrow => 0
  | .arrow, .blank, .back => 0
  | .arrow, .arrow, .blank => 0
  | .arrow, .arrow, .arrow => 0
  | .arrow, .arrow, .back => 0
  | .arrow, .back, .blank => 0
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 0
  | .back, .blank, .blank => 193648600365678324000
  | .back, .blank, .arrow => 1443295157569762720
  | .back, .blank, .back => 365906170544010946400
  | .back, .arrow, .blank => 366495627192007775040
  | .back, .arrow, .arrow => 19900931497280
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 20029450770400
  | .back, .back, .arrow => 25679782963081566080
  | .back, .back, .back => 452025252346812160

def w121 : Mark → Mark → Mark → ℤ
  | .blank, .blank, .blank => 32681671058135119206
  | .blank, .blank, .arrow => 19876901958880
  | .blank, .blank, .back => 0
  | .blank, .arrow, .blank => 365906170544010946400
  | .blank, .arrow, .arrow => 452025252346812160
  | .blank, .arrow, .back => 0
  | .blank, .back, .blank => 365906170544010946400
  | .blank, .back, .arrow => 365940494028463297760
  | .blank, .back, .back => 0
  | .arrow, .blank, .blank => 0
  | .arrow, .blank, .arrow => 0
  | .arrow, .blank, .back => 0
  | .arrow, .arrow, .blank => 0
  | .arrow, .arrow, .arrow => 0
  | .arrow, .arrow, .back => 0
  | .arrow, .back, .blank => 0
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 0
  | .back, .blank, .blank => 19876901958880
  | .back, .blank, .arrow => 26774180728492755840
  | .back, .blank, .back => 0
  | .back, .arrow, .blank => 365940494028463297760
  | .back, .arrow, .arrow => 339269421235197745440
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 452025252346812160
  | .back, .back, .arrow => 339269421235197745440
  | .back, .back, .back => 0

def w122 : Mark → Mark → Mark → ℤ
  | .blank, .blank, .blank => 32067341875462516960
  | .blank, .blank, .arrow => 366495627192007775040
  | .blank, .blank, .back => 366495627192007775040
  | .blank, .arrow, .blank => 0
  | .blank, .arrow, .arrow => 0
  | .blank, .arrow, .back => 0
  | .blank, .back, .blank => 19878407957600
  | .blank, .back, .arrow => 365940494028463297760
  | .blank, .back, .back => 19900931497280
  | .arrow, .blank, .blank => 0
  | .arrow, .blank, .arrow => 0
  | .arrow, .blank, .back => 0
  | .arrow, .arrow, .blank => 0
  | .arrow, .arrow, .arrow => 0
  | .arrow, .arrow, .back => 0
  | .arrow, .back, .blank => 0
  | .arrow, .back, .arrow => 0
  | .arrow, .back, .back => 0
  | .back, .blank, .blank => 19878407957600
  | .back, .blank, .arrow => 19900931497280
  | .back, .blank, .back => 365940494028463297760
  | .back, .arrow, .blank => 0
  | .back, .arrow, .arrow => 0
  | .back, .arrow, .back => 0
  | .back, .back, .blank => 27179275287355986880
  | .back, .back, .arrow => 339269421235197745440
  | .back, .back, .back => 339269421235197745440

end Four

end Chc
