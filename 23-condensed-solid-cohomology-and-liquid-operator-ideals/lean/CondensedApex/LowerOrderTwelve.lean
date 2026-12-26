import CondensedApex.LowerTable

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192

namespace CondensedApex.Rejection
open CondensedDeepExt.Mixture

def signs21 : Table := decode fun i =>
    if i = 0 then 176518460300 else
    if i = 1 then 169543697232 else
    if i = 2 then 113745592704 else
    if i = 3 then 176421724896 else
    if i = 4 then 175647841680 else
    if i = 5 then 168682892736 else
    if i = 6 then 105998352240 else
    if i = 7 then 106696560720 else
    if i = 8 then 112980437040 else
    if i = 9 then 169535323920 else
    if i = 10 then 113670232896 else
    if i = 11 then 175743486624 else
    0

def rows21 : ListN := fun i =>
    if i = 0 then 1000000000000 else
    if i = 1 then 500000000000 else
    if i = 2 then 500000000000 else
    if i = 3 then 500000000000 else
    if i = 4 then 500000000000 else
    if i = 5 then 500000000000 else
    if i = 6 then 500000000000 else
    if i = 7 then 500000000000 else
    if i = 8 then 500000000000 else
    if i = 9 then 500000000000 else
    if i = 10 then 500000000000 else
    if i = 11 then 500000000000 else
    0

def left21 : Table := decode fun i =>
    if i = 0 then 141214774802 else
    if i = 1 then 141209985352 else
    if i = 2 then 141214295848 else
    if i = 3 then 138115404328 else
    if i = 4 then 172638867290 else
    if i = 5 then 141176498738 else
    if i = 6 then 172547998816 else
    if i = 7 then 109791251680 else
    if i = 8 then 106002551200 else
    if i = 9 then 113707323040 else
    if i = 10 then 105911076182 else
    if i = 11 then 113746761842 else
    0

def right21 : Table := decode fun i =>
    if i = 0 then 176083150990 else
    if i = 1 then 144739284232 else
    if i = 2 then 172557038488 else
    if i = 3 then 169147313752 else
    if i = 4 then 141262597930 else
    if i = 5 then 141602188810 else
    if i = 6 then 172595821288 else
    if i = 7 then 137727983848 else
    if i = 8 then 141214237528 else
    if i = 9 then 141602188648 else
    if i = 10 then 141214768241 else
    if i = 11 then 141214827289 else
    0

def caps21 : ListN := fun i =>
    if i = 0 then 12331060371678657 else
    if i = 1 then 9085602964184927 else
    if i = 2 then 9085602964184927 else
    if i = 3 then 9085602964184927 else
    if i = 4 then 10400419115284174 else
    if i = 5 then 10400419115284174 else
    if i = 6 then 9085602964184927 else
    if i = 7 then 9085602964184927 else
    if i = 8 then 9085602964184927 else
    if i = 9 then 9085602964184927 else
    if i = 10 then 15536162529797605 else
    if i = 11 then 9787169102946519 else
    0

theorem reject21 : Reject 12 103100000000000000000 signs21 rows21 rows21 :=
  boxes (Y := left21) (X := right21) (u := caps21) (by decide +kernel) (by decide +kernel)

def cols22 : ListN := fun i =>
    if i = 0 then 500000000000 else
    if i = 1 then 500000000000 else
    if i = 2 then 1000000000000 else
    if i = 3 then 500000000000 else
    if i = 4 then 500000000000 else
    if i = 5 then 500000000000 else
    if i = 6 then 500000000000 else
    if i = 7 then 500000000000 else
    if i = 8 then 500000000000 else
    if i = 9 then 500000000000 else
    if i = 10 then 500000000000 else
    if i = 11 then 500000000000 else
    0

def left22 : Table := decode fun i =>
    if i = 0 then 109833708632 else
    if i = 1 then 141602188810 else
    if i = 2 then 144701611690 else
    if i = 3 then 141210516712 else
    if i = 4 then 172638867290 else
    if i = 5 then 172590520730 else
    if i = 6 then 140784306952 else
    if i = 7 then 138072416584 else
    if i = 8 then 144658441048 else
    if i = 9 then 141263136670 else
    if i = 10 then 176432247122 else
    if i = 11 then 168683943938 else
    0

def right22 : Table := decode fun i =>
    if i = 0 then 141602255078 else
    if i = 1 then 141640458312 else
    if i = 2 then 141176562816 else
    if i = 3 then 140865664000 else
    if i = 4 then 141262597930 else
    if i = 5 then 176082612250 else
    if i = 6 then 141214709200 else
    if i = 7 then 169109043448 else
    if i = 8 then 141602182168 else
    if i = 9 then 141214768968 else
    if i = 10 then 141215299681 else
    if i = 11 then 141214768321 else
    0

def caps22 : ListN := fun i =>
    if i = 0 then 12331060371678657 else
    if i = 1 then 9085602964184927 else
    if i = 2 then 9085602964184927 else
    if i = 3 then 9085602964184927 else
    if i = 4 then 10400419115284174 else
    if i = 5 then 10400419115284174 else
    if i = 6 then 9085602964184927 else
    if i = 7 then 9085602964184927 else
    if i = 8 then 9085602964184927 else
    if i = 9 then 9085602964184927 else
    if i = 10 then 9787169102946519 else
    if i = 11 then 15536162529797605 else
    0

theorem reject22 : Reject 12 103100000000000000000 signs21 rows21 cols22 :=
  boxes (Y := left22) (X := right22) (u := caps22) (by decide +kernel) (by decide +kernel)

def rows23 : ListN := fun i =>
    if i = 0 then 1000000000000 else
    if i = 1 then 1000000000000 else
    if i = 2 then 1000000000000 else
    if i = 3 then 1000000000000 else
    if i = 4 then 1000000000000 else
    if i = 5 then 1000000000000 else
    if i = 6 then 566458466000 else
    if i = 7 then 566458466000 else
    if i = 8 then 566458466000 else
    if i = 9 then 566458466000 else
    if i = 10 then 566458466000 else
    if i = 11 then 566458466000 else
    0

def left23 : Table := decode fun i =>
    if i = 0 then 141214768241 else
    if i = 1 then 141214761670 else
    if i = 2 then 141214709110 else
    if i = 3 then 141214768969 else
    if i = 4 then 141214774792 else
    if i = 5 then 141214827208 else
    if i = 6 then 141215299681 else
    if i = 7 then 137723200870 else
    if i = 8 then 141257814961 else
    if i = 9 then 141602188729 else
    if i = 10 then 144696769672 else
    if i = 11 then 172595827849 else
    0

def right23 : Table := decode fun i =>
    if i = 0 then 176518460300 else
    if i = 1 then 109833767024 else
    if i = 2 then 141215293760 else
    if i = 3 then 176421724896 else
    if i = 4 then 144266840464 else
    if i = 5 then 168683418256 else
    if i = 6 then 105998352240 else
    if i = 7 then 172246139672 else
    if i = 8 then 112980437040 else
    if i = 9 then 169535323920 else
    if i = 10 then 144701604328 else
    if i = 11 then 175743486624 else
    0

def caps23 : ListN := fun i =>
    if i = 0 then 19937514281940584 else
    if i = 1 then 21995695016776421 else
    if i = 2 then 21995695016776421 else
    if i = 3 then 19937514281940584 else
    if i = 4 then 17334496236102609 else
    if i = 5 then 17334496236102609 else
    if i = 6 then 13649488997382633 else
    if i = 7 then 11867428020561824 else
    if i = 8 then 13649488997382633 else
    if i = 9 then 13649488997382633 else
    if i = 10 then 15058547062369873 else
    if i = 11 then 13649488997382633 else
    0

theorem reject23 : Reject 12 103100000000000000000 signs21 rows23 rows23 :=
  boxes (Y := left23) (X := right23) (u := caps23) (by decide +kernel) (by decide +kernel)

def cols24 : ListN := fun i =>
    if i = 0 then 1000000000000 else
    if i = 1 then 566458466000 else
    if i = 2 then 1000000000000 else
    if i = 3 then 1000000000000 else
    if i = 4 then 1000000000000 else
    if i = 5 then 1000000000000 else
    if i = 6 then 566458466000 else
    if i = 7 then 566458466000 else
    if i = 8 then 566458466000 else
    if i = 9 then 566458466000 else
    if i = 10 then 1000000000000 else
    if i = 11 then 566458466000 else
    0

def left24 : Table := decode fun i =>
    if i = 0 then 141214768232 else
    if i = 1 then 141214760950 else
    if i = 2 then 141214709110 else
    if i = 3 then 141214236799 else
    if i = 4 then 141214768250 else
    if i = 5 then 137723200870 else
    if i = 6 then 140784301030 else
    if i = 7 then 141559142008 else
    if i = 8 then 172595827849 else
    if i = 9 then 144696769672 else
    if i = 10 then 141215293849 else
    if i = 11 then 141214709272 else
    0

def right24 : Table := decode fun i =>
    if i = 0 then 144702149774 else
    if i = 1 then 106394753192 else
    if i = 2 then 141215293760 else
    if i = 3 then 176818125848 else
    if i = 4 then 173031078766 else
    if i = 5 then 172246139672 else
    if i = 6 then 141171656000 else
    if i = 7 then 169492211680 else
    if i = 8 then 175743486624 else
    if i = 9 then 144701604328 else
    if i = 10 then 141601709848 else
    if i = 11 then 113746118224 else
    0

def caps24 : ListN := fun i =>
    if i = 0 then 21995695016776421 else
    if i = 1 then 19937514281940584 else
    if i = 2 then 21016993633090911 else
    if i = 3 then 12362271706670873 else
    if i = 4 then 17334496236102609 else
    if i = 5 then 11867428020561824 else
    if i = 6 then 14388515002232922 else
    if i = 7 then 12820385595380515 else
    if i = 8 then 13649488997382633 else
    if i = 9 then 15058547062369873 else
    if i = 10 then 20951330536132282 else
    if i = 11 then 18726460818928706 else
    0

theorem reject24 : Reject 12 103100000000000000000 signs21 rows23 cols24 :=
  boxes (Y := left24) (X := right24) (u := caps24) (by decide +kernel) (by decide +kernel)

def rows25 : ListN := fun i =>
    if i = 0 then 1431452511219 else
    if i = 1 then 1389406893119 else
    if i = 2 then 414291490384 else
    if i = 3 then 479163655898 else
    if i = 4 then 1343576413948 else
    if i = 5 then 1153860314475 else
    if i = 6 then 1425035373278 else
    if i = 7 then 1081562187708 else
    if i = 8 then 1392431301316 else
    if i = 9 then 680869414541 else
    if i = 10 then 727251301492 else
    if i = 11 then 808331697302 else
    0

def cols25 : ListN := fun i =>
    if i = 0 then 1026717328977 else
    if i = 1 then 614784266502 else
    if i = 2 then 900332139857 else
    if i = 3 then 895150555527 else
    if i = 4 then 1191575289625 else
    if i = 5 then 1392175832201 else
    if i = 6 then 527482755820 else
    if i = 7 then 370422815963 else
    if i = 8 then 1726188980629 else
    if i = 9 then 880463783112 else
    if i = 10 then 1133224598933 else
    if i = 11 then 1087405162961 else
    0

def left25 : Table := decode fun i =>
    if i = 0 then 141171721520 else
    if i = 1 then 141214709182 else
    if i = 2 then 141214768321 else
    if i = 3 then 141214768969 else
    if i = 4 then 141214230238 else
    if i = 5 then 141214827280 else
    if i = 6 then 141215293120 else
    if i = 7 then 141219551209 else
    if i = 8 then 140827347751 else
    if i = 9 then 141645235532 else
    if i = 10 then 144701552641 else
    if i = 11 then 172595827849 else
    0

def right25 : Table := decode fun i =>
    if i = 0 then 172983779870 else
    if i = 1 then 113316241496 else
    if i = 2 then 110210912274 else
    if i = 3 then 176421724896 else
    if i = 4 then 141606439520 else
    if i = 5 then 140784365992 else
    if i = 6 then 106390023520 else
    if i = 7 then 106696560720 else
    if i = 8 then 116428892990 else
    if i = 9 then 144749448670 else
    if i = 10 then 113670232896 else
    if i = 11 then 175743486624 else
    0

def caps25 : ListN := fun i =>
    if i = 0 then 26139460891429315 else
    if i = 1 then 24142826584590975 else
    if i = 2 then 12064886383912166 else
    if i = 3 then 14412452698462777 else
    if i = 4 then 23594142523630100 else
    if i = 5 then 30530949619904932 else
    if i = 6 then 33286854953997332 else
    if i = 7 then 24799883772672078 else
    if i = 8 then 16053242189107774 else
    if i = 9 then 34078286844417050 else
    if i = 10 then 19034361792567494 else
    if i = 11 then 20424043239148810 else
    0

theorem reject25 : Reject 12 103100000000000000000 signs21 rows25 cols25 :=
  boxes (Y := left25) (X := right25) (u := caps25) (by decide +kernel) (by decide +kernel)

end CondensedApex.Rejection
