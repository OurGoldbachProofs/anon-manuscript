import CondensedApex.LowerTable

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192

namespace CondensedApex.Rejection
open CondensedDeepExt.Mixture

def signs15 : Table := decode fun i =>
    if i = 0 then 26904200 else
    if i = 1 then 17218688 else
    if i = 2 then 16273760 else
    if i = 3 then 25723040 else
    if i = 4 then 16144160 else
    if i = 5 then 25826720 else
    if i = 6 then 26771360 else
    if i = 7 then 17324960 else
    0

def rows15 : ListN := fun i =>
    if i = 0 then 1021155122799 else
    if i = 1 then 676103563105 else
    if i = 2 then 632784566193 else
    if i = 3 then 402931687904 else
    if i = 4 then 640888828772 else
    if i = 5 then 412202706601 else
    if i = 6 then 434602724907 else
    if i = 7 then 267956301573 else
    0

def cols15 : ListN := fun i =>
    if i = 0 then 1027726688237 else
    if i = 1 then 660855696076 else
    if i = 2 then 641642627247 else
    if i = 3 then 417376280799 else
    if i = 4 then 673607557327 else
    if i = 5 then 411580376077 else
    if i = 6 then 438774060412 else
    if i = 7 then 261750472641 else
    0

def left15 : Table := decode fun i =>
    if i = 0 then 21523370 else
    if i = 1 then 17218688 else
    if i = 2 then 16208950 else
    if i = 3 then 21471520 else
    if i = 4 then 21588160 else
    if i = 5 then 25774870 else
    if i = 6 then 26904190 else
    if i = 7 then 12017200 else
    0

def right15 : Table := decode fun i =>
    if i = 0 then 26904191 else
    if i = 1 then 21523369 else
    if i = 2 then 6118213 else
    if i = 3 then 21465040 else
    if i = 4 then 21516880 else
    if i = 5 then 26366107 else
    if i = 6 then 16208951 else
    if i = 7 then 31089298 else
    0

def caps15 : ListN := fun i =>
    if i = 0 then 15590040023184162 else
    if i = 1 then 10824353986775749 else
    if i = 2 then 7240360146637892 else
    if i = 3 then 7324087628868684 else
    if i = 4 then 9965129967436635 else
    if i = 5 then 7852497862090369 else
    if i = 6 then 12275041466166136 else
    if i = 7 then 4024975678061318 else
    0

theorem reject15 : Reject 8 102930000000000000000 signs15 rows15 cols15 :=
  boxes (Y := left15) (X := right15) (u := caps15) (by decide +kernel) (by decide +kernel)

def rows16 : ListN := fun i =>
    if i = 0 then 954926060174 else
    if i = 1 then 642510071960 else
    if i = 2 then 617181635456 else
    if i = 3 then 417859122012 else
    if i = 4 then 641346760946 else
    if i = 5 then 404031672457 else
    if i = 6 then 413029632269 else
    if i = 7 then 266329401332 else
    0

def cols16 : ListN := fun i =>
    if i = 0 then 938515273102 else
    if i = 1 then 627622968002 else
    if i = 2 then 638774383026 else
    if i = 3 then 420838091428 else
    if i = 4 then 634278273244 else
    if i = 5 then 410395552350 else
    if i = 6 then 397868881485 else
    if i = 7 then 258981024580 else
    0

def left16 : Table := decode fun i =>
    if i = 0 then 21523442 else
    if i = 1 then 16273760 else
    if i = 2 then 16681342 else
    if i = 3 then 20999200 else
    if i = 4 then 22060624 else
    if i = 5 then 26247118 else
    if i = 6 then 26904118 else
    if i = 7 then 12489592 else
    0

def right16 : Table := decode fun i =>
    if i = 0 then 26904119 else
    if i = 1 then 21523441 else
    if i = 2 then 7062925 else
    if i = 3 then 20992648 else
    if i = 4 then 21516808 else
    if i = 5 then 26838499 else
    if i = 6 then 16681343 else
    if i = 7 then 31089298 else
    0

def caps16 : ListN := fun i =>
    if i = 0 then 14270452050639645 else
    if i = 1 then 10323378290952126 else
    if i = 2 then 6785702033514981 else
    if i = 3 then 7319876121918385 else
    if i = 4 then 9764689600728246 else
    if i = 5 then 7373372324769934 else
    if i = 6 then 11614498010961096 else
    if i = 7 then 4027635591593028 else
    0

theorem reject16 : Reject 8 102930000000000000000 signs15 rows16 cols16 :=
  boxes (Y := left16) (X := right16) (u := caps16) (by decide +kernel) (by decide +kernel)

def rows17 : ListN := fun i =>
    if i = 0 then 977025893313 else
    if i = 1 then 643711423597 else
    if i = 2 then 652111185584 else
    if i = 3 then 409424946170 else
    if i = 4 then 662489426564 else
    if i = 5 then 404329206256 else
    if i = 6 then 415538473215 else
    if i = 7 then 263582416183 else
    0

def cols17 : ListN := fun i =>
    if i = 0 then 985816123277 else
    if i = 1 then 654209764109 else
    if i = 2 then 618398369371 else
    if i = 3 then 390423645173 else
    if i = 4 then 630925946480 else
    if i = 5 then 423536081978 else
    if i = 6 then 387007879035 else
    if i = 7 then 261911378546 else
    0

def caps17 : ListN := fun i =>
    if i = 0 then 14797187916199767 else
    if i = 1 then 10238253086356120 else
    if i = 2 then 6867966830433992 else
    if i = 3 then 7118394077669626 else
    if i = 4 then 9952938202883875 else
    if i = 5 then 7378786178347646 else
    if i = 6 then 12027905521677286 else
    if i = 7 then 4036153473726857 else
    0

theorem reject17 : Reject 8 102930000000000000000 signs15 rows17 cols17 :=
  boxes (Y := left16) (X := right16) (u := caps17) (by decide +kernel) (by decide +kernel)

def rows18 : ListN := fun i =>
    if i = 0 then 996666108771 else
    if i = 1 then 645738562443 else
    if i = 2 then 630124062611 else
    if i = 3 then 381231885714 else
    if i = 4 then 591046373116 else
    if i = 5 then 360894770092 else
    if i = 6 then 384434381491 else
    if i = 7 then 244719197224 else
    0

def cols18 : ListN := fun i =>
    if i = 0 then 1047575553620 else
    if i = 1 then 625738627442 else
    if i = 2 then 658133715347 else
    if i = 3 then 455473470087 else
    if i = 4 then 663400629583 else
    if i = 5 then 469400247587 else
    if i = 6 then 471013869477 else
    if i = 7 then 233187191154 else
    0

def caps18 : ListN := fun i =>
    if i = 0 then 15412329151530630 else
    if i = 1 then 10457052798706063 else
    if i = 2 then 6486567577556974 else
    if i = 3 then 7690408312915311 else
    if i = 4 then 9586772247251433 else
    if i = 5 then 7808286314217801 else
    if i = 6 then 11968842684360199 else
    if i = 7 then 3554367278935835 else
    0

theorem reject18 : Reject 8 102930000000000000000 signs15 rows18 cols18 :=
  boxes (Y := left16) (X := right16) (u := caps18) (by decide +kernel) (by decide +kernel)

def signs19 : Table := decode fun i =>
    if i = 0 then 26904200 else
    if i = 1 then 26784480 else
    if i = 2 then 25826736 else
    if i = 3 then 17207040 else
    if i = 4 then 25723200 else
    if i = 5 then 16275216 else
    if i = 6 then 17336784 else
    if i = 7 then 26890896 else
    0

def rows19 : ListN := fun i =>
    if i = 0 then 1000000000000 else
    if i = 1 then 500000000000 else
    if i = 2 then 500000000000 else
    if i = 3 then 500000000000 else
    if i = 4 then 500000000000 else
    if i = 5 then 500000000000 else
    if i = 6 then 500000000000 else
    if i = 7 then 500000000000 else
    0

def cols19 : ListN := fun i =>
    if i = 0 then 500000000000 else
    if i = 1 then 1000000000000 else
    if i = 2 then 500000000000 else
    if i = 3 then 500000000000 else
    if i = 4 then 500000000000 else
    if i = 5 then 500000000000 else
    if i = 6 then 500000000000 else
    if i = 7 then 500000000000 else
    0

def left19 : Table := decode fun i =>
    if i = 0 then 21523361 else
    if i = 1 then 16733920 else
    if i = 2 then 21523432 else
    if i = 3 then 20992648 else
    if i = 4 then 22055530 else
    if i = 5 then 26312980 else
    if i = 6 then 16746952 else
    if i = 7 then 21582409 else
    0

def right19 : Table := decode fun i =>
    if i = 0 then 26904200 else
    if i = 1 then 21522640 else
    if i = 2 then 21044488 else
    if i = 3 then 21458488 else
    if i = 4 then 17271912 else
    if i = 5 then 26306328 else
    if i = 6 then 20939512 else
    if i = 7 then 16275216 else
    0

def caps19 : ListN := fun i =>
    if i = 0 then 14010196653301560 else
    if i = 1 then 10772173450182400 else
    if i = 2 then 7937005259862163 else
    if i = 3 then 9564655913883808 else
    if i = 4 then 7937005259862163 else
    if i = 5 then 7937005259862163 else
    if i = 6 then 7937005259862163 else
    if i = 7 then 8825870838336554 else
    0

theorem reject19 : Reject 8 102930000000000000000 signs19 rows19 cols19 :=
  boxes (Y := left19) (X := right19) (u := caps19) (by decide +kernel) (by decide +kernel)

def rows20 : ListN := fun i =>
    if i = 0 then 1000000000000 else
    if i = 1 then 1000000000000 else
    if i = 2 then 1000000000000 else
    if i = 3 then 1000000000000 else
    if i = 4 then 500000000000 else
    if i = 5 then 500000000000 else
    if i = 6 then 500000000000 else
    if i = 7 then 500000000000 else
    0

def cols20 : ListN := fun i =>
    if i = 0 then 1000000000000 else
    if i = 1 then 500000000000 else
    if i = 2 then 500000000000 else
    if i = 3 then 1000000000000 else
    if i = 4 then 1000000000000 else
    if i = 5 then 1000000000000 else
    if i = 6 then 500000000000 else
    if i = 7 then 500000000000 else
    0

def left20 : Table := decode fun i =>
    if i = 0 then 21523352 else
    if i = 1 then 21523370 else
    if i = 2 then 25775536 else
    if i = 3 then 12009910 else
    if i = 4 then 21457750 else
    if i = 5 then 11904934 else
    if i = 6 then 22054801 else
    if i = 7 then 26307139 else
    0

def right20 : Table := decode fun i =>
    if i = 0 then 21583220 else
    if i = 1 then 26844340 else
    if i = 2 then 17213512 else
    if i = 3 then 16740400 else
    if i = 4 then 22047512 else
    if i = 5 then 21464392 else
    if i = 6 then 13026936 else
    if i = 7 then 21516888 else
    0

def caps20 : ListN := fun i =>
    if i = 0 then 18662555784112082 else
    if i = 1 then 15182944859402895 else
    if i = 2 then 18420157493231406 else
    if i = 3 then 7937005259862163 else
    if i = 4 then 11756673438627904 else
    if i = 5 then 10772173450182400 else
    if i = 6 then 9564655913883808 else
    if i = 7 then 17784466522477716 else
    0

theorem reject20 : Reject 8 102930000000000000000 signs19 rows20 cols20 :=
  boxes (Y := left20) (X := right20) (u := caps20) (by decide +kernel) (by decide +kernel)

end CondensedApex.Rejection
