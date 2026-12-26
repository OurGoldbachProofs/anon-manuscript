import CondensedApex.LowerTable

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192

namespace CondensedApex.Rejection
open CondensedDeepExt.Mixture

def signs9 : Table := decode fun i =>
    if i = 0 then 26904200 else
    if i = 1 then 17218688 else
    if i = 2 then 16273760 else
    if i = 3 then 25723040 else
    if i = 4 then 16144160 else
    if i = 5 then 25826720 else
    if i = 6 then 26771360 else
    if i = 7 then 17324960 else
    0

def rows9 : ListN := fun i =>
    if i = 0 then 1000000000000 else
    if i = 1 then 500000000000 else
    if i = 2 then 500000000000 else
    if i = 3 then 500000000000 else
    if i = 4 then 500000000000 else
    if i = 5 then 500000000000 else
    if i = 6 then 500000000000 else
    if i = 7 then 500000000000 else
    0

def left9 : Table := decode fun i =>
    if i = 0 then 21523361 else
    if i = 1 then 22113940 else
    if i = 2 then 21523432 else
    if i = 3 then 21530650 else
    if i = 4 then 21529192 else
    if i = 5 then 20932960 else
    if i = 6 then 21995752 else
    if i = 7 then 26306329 else
    0

def right9 : Table := decode fun i =>
    if i = 0 then 26904200 else
    if i = 1 then 21522632 else
    if i = 2 then 21050896 else
    if i = 3 then 20933600 else
    if i = 4 then 16733920 else
    if i = 5 then 16746952 else
    if i = 6 then 21995680 else
    if i = 7 then 17324960 else
    0

def caps9 : ListN := fun i =>
    if i = 0 then 14010196653301560 else
    if i = 1 then 10772173450182400 else
    if i = 2 then 7937005259862163 else
    if i = 3 then 9564655913883808 else
    if i = 4 then 7937005259862163 else
    if i = 5 then 7937005259862163 else
    if i = 6 then 7937005259862163 else
    if i = 7 then 8825870838336554 else
    0

theorem reject9 : Reject 8 102930000000000000000 signs9 rows9 rows9 :=
  boxes (Y := left9) (X := right9) (u := caps9) (by decide +kernel) (by decide +kernel)

def rows10 : ListN := fun i =>
    if i = 0 then 1000000000000 else
    if i = 1 then 642480492501 else
    if i = 2 then 642480492501 else
    if i = 3 then 412781183244 else
    if i = 4 then 642480492501 else
    if i = 5 then 412781183244 else
    if i = 6 then 412781183244 else
    if i = 7 then 265203857906 else
    0

def left10 : Table := decode fun i =>
    if i = 0 then 26904191 else
    if i = 1 then 21523369 else
    if i = 2 then 6118213 else
    if i = 3 then 21465040 else
    if i = 4 then 21516880 else
    if i = 5 then 26366107 else
    if i = 6 then 16208951 else
    if i = 7 then 26306329 else
    0

def right10 : Table := decode fun i =>
    if i = 0 then 21523370 else
    if i = 1 then 17218688 else
    if i = 2 then 16208950 else
    if i = 3 then 21471520 else
    if i = 4 then 21588160 else
    if i = 5 then 25774870 else
    if i = 6 then 26904190 else
    if i = 7 then 2511040 else
    0

def caps10 : ListN := fun i =>
    if i = 0 then 15037903541515729 else
    if i = 1 then 10519171421366825 else
    if i = 2 then 6921258922160912 else
    if i = 3 then 7352440568860334 else
    if i = 4 then 9874722324164373 else
    if i = 5 then 7596441041256125 else
    if i = 6 then 12040993823184615 else
    if i = 7 then 4076099565186118 else
    0

theorem reject10 : Reject 8 102930000000000000000 signs9 rows10 rows10 :=
  boxes (Y := left10) (X := right10) (u := caps10) (by decide +kernel) (by decide +kernel)

def rows11 : ListN := fun i =>
    if i = 0 then 990365208593 else
    if i = 1 then 634334039315 else
    if i = 2 then 604015451586 else
    if i = 3 then 413967687289 else
    if i = 4 then 636948438305 else
    if i = 5 then 430042433686 else
    if i = 6 then 393709270890 else
    if i = 7 then 274479868745 else
    0

def cols11 : ListN := fun i =>
    if i = 0 then 999436663339 else
    if i = 1 then 659780510561 else
    if i = 2 then 640003615204 else
    if i = 3 then 384404685302 else
    if i = 4 then 613427394349 else
    if i = 5 then 431964448596 else
    if i = 6 then 399545874912 else
    if i = 7 then 249388971744 else
    0

def left11 : Table := decode fun i =>
    if i = 0 then 21523442 else
    if i = 1 then 16273760 else
    if i = 2 then 16681342 else
    if i = 3 then 20999200 else
    if i = 4 then 22060624 else
    if i = 5 then 26247118 else
    if i = 6 then 26904118 else
    if i = 7 then 12489592 else
    0

def right11 : Table := decode fun i =>
    if i = 0 then 26904119 else
    if i = 1 then 21523441 else
    if i = 2 then 7062925 else
    if i = 3 then 20992648 else
    if i = 4 then 21516808 else
    if i = 5 then 26838499 else
    if i = 6 then 16681343 else
    if i = 7 then 31089298 else
    0

def caps11 : ListN := fun i =>
    if i = 0 then 14712644437907482 else
    if i = 1 then 10392640205242243 else
    if i = 2 then 7093543587321237 else
    if i = 3 then 7038812653467557 else
    if i = 4 then 9728463758657053 else
    if i = 5 then 7152324028904637 else
    if i = 6 then 12028076523768170 else
    if i = 7 then 3900475319276895 else
    0

theorem reject11 : Reject 8 102930000000000000000 signs9 rows11 cols11 :=
  boxes (Y := left11) (X := right11) (u := caps11) (by decide +kernel) (by decide +kernel)

def rows12 : ListN := fun i =>
    if i = 0 then 1007419859026 else
    if i = 1 then 609668860682 else
    if i = 2 then 624971243901 else
    if i = 3 then 384725697468 else
    if i = 4 then 592561108358 else
    if i = 5 then 404454341402 else
    if i = 6 then 416551068034 else
    if i = 7 then 270282011195 else
    0

def cols12 : ListN := fun i =>
    if i = 0 then 967048777766 else
    if i = 1 then 621851408797 else
    if i = 2 then 657930539365 else
    if i = 3 then 418795158629 else
    if i = 4 then 634377107429 else
    if i = 5 then 408889976851 else
    if i = 6 then 402985250668 else
    if i = 7 then 266362835914 else
    0

def left12 : Table := decode fun i =>
    if i = 0 then 21529922 else
    if i = 1 then 16144160 else
    if i = 2 then 16739662 else
    if i = 3 then 21051040 else
    if i = 4 then 21995824 else
    if i = 5 then 26292478 else
    if i = 6 then 26897638 else
    if i = 7 then 12547912 else
    0

def right12 : Table := decode fun i =>
    if i = 0 then 26897639 else
    if i = 1 then 21529921 else
    if i = 2 then 7173085 else
    if i = 3 then 21050968 else
    if i = 4 then 21523288 else
    if i = 5 then 26896819 else
    if i = 6 then 16739663 else
    if i = 7 then 31089298 else
    0

def caps12 : ListN := fun i =>
    if i = 0 then 14711164239342604 else
    if i = 1 then 10263429233675477 else
    if i = 2 then 6737036802773357 else
    if i = 3 then 7129190640478094 else
    if i = 4 then 9658552384777574 else
    if i = 5 then 7177925662742258 else
    if i = 6 then 11598126908087419 else
    if i = 7 then 4092941876594046 else
    0

theorem reject12 : Reject 8 102930000000000000000 signs9 rows12 cols12 :=
  boxes (Y := left12) (X := right12) (u := caps12) (by decide +kernel) (by decide +kernel)

def rows13 : ListN := fun i =>
    if i = 0 then 971588077326 else
    if i = 1 then 654220280477 else
    if i = 2 then 653267622440 else
    if i = 3 then 412180436115 else
    if i = 4 then 636084896048 else
    if i = 5 then 403458788320 else
    if i = 6 then 412974671608 else
    if i = 7 then 275327338889 else
    0

def cols13 : ListN := fun i =>
    if i = 0 then 977844688031 else
    if i = 1 then 653681081061 else
    if i = 2 then 637545532864 else
    if i = 3 then 413803265430 else
    if i = 4 then 643070501210 else
    if i = 5 then 421940470380 else
    if i = 6 then 406016142696 else
    if i = 7 then 269976792357 else
    0

def caps13 : ListN := fun i =>
    if i = 0 then 14839593728938767 else
    if i = 1 then 10418679927412733 else
    if i = 2 then 6963979603529384 else
    if i = 3 then 7332530960927080 else
    if i = 4 then 9954274154414543 else
    if i = 5 then 7643953335380490 else
    if i = 6 then 11944148740962806 else
    if i = 7 then 4154936108761828 else
    0

theorem reject13 : Reject 8 102930000000000000000 signs9 rows13 cols13 :=
  boxes (Y := left11) (X := right11) (u := caps13) (by decide +kernel) (by decide +kernel)

def rows14 : ListN := fun i =>
    if i = 0 then 1034138204126 else
    if i = 1 then 625281223682 else
    if i = 2 then 604065257802 else
    if i = 3 then 401343664766 else
    if i = 4 then 677807798122 else
    if i = 5 then 411609526649 else
    if i = 6 then 403560900733 else
    if i = 7 then 262374015295 else
    0

def cols14 : ListN := fun i =>
    if i = 0 then 982970290395 else
    if i = 1 then 642973150685 else
    if i = 2 then 657124074155 else
    if i = 3 then 419826047021 else
    if i = 4 then 638288210272 else
    if i = 5 then 407662814291 else
    if i = 6 then 420504415929 else
    if i = 7 then 270507737986 else
    0

def left14 : Table := decode fun i =>
    if i = 0 then 26904119 else
    if i = 1 then 21523441 else
    if i = 2 then 7062925 else
    if i = 3 then 20992648 else
    if i = 4 then 21516808 else
    if i = 5 then 26838499 else
    if i = 6 then 16681343 else
    if i = 7 then 26306329 else
    0

def right14 : Table := decode fun i =>
    if i = 0 then 21523442 else
    if i = 1 then 16273760 else
    if i = 2 then 16681342 else
    if i = 3 then 20999200 else
    if i = 4 then 22060624 else
    if i = 5 then 26247118 else
    if i = 6 then 26904118 else
    if i = 7 then 3455824 else
    0

def caps14 : ListN := fun i =>
    if i = 0 then 15139442319000077 else
    if i = 1 then 10085377609776828 else
    if i = 2 then 6938890603611762 else
    if i = 3 then 7244886355826899 else
    if i = 4 then 9994290549681716 else
    if i = 5 then 7566691225458645 else
    if i = 6 then 12271886304632330 else
    if i = 7 then 4096828762854336 else
    0

theorem reject14 : Reject 8 102930000000000000000 signs9 rows14 cols14 :=
  boxes (Y := left14) (X := right14) (u := caps14) (by decide +kernel) (by decide +kernel)

end CondensedApex.Rejection
