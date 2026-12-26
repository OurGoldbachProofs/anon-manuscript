import CondensedApex.LowerTable

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192

namespace CondensedApex.Rejection
open CondensedDeepExt.Mixture

def signs1 : Table := decode fun i =>
    if i = 0 then 4100 else
    if i = 1 then 2624 else
    if i = 2 then 2480 else
    if i = 3 then 3920 else
    0

def rows1 : ListN := fun i =>
    if i = 0 then 1000000000000 else
    if i = 1 then 566458466000 else
    if i = 2 then 566458466000 else
    if i = 3 then 566458466000 else
    0

def left1 : Table := decode fun i =>
    if i = 0 then 4009 else
    if i = 1 then 3361 else
    if i = 2 then 3289 else
    if i = 3 then 4100 else
    0

def right1 : Table := decode fun i =>
    if i = 0 then 3100 else
    if i = 1 then 1660 else
    if i = 2 then 1804 else
    if i = 3 then 4100 else
    0

def caps1 : ListN := fun i =>
    if i = 0 then 7440076933308406 else
    if i = 1 then 7440076933308406 else
    if i = 2 then 7440076933308406 else
    if i = 3 then 15675628775699231 else
    0

theorem reject1 : Reject 4 103313168300000000000 signs1 rows1 rows1 :=
  boxes (Y := left1) (X := right1) (u := caps1) (by decide +kernel) (by decide +kernel)

def rows3 : ListN := fun i =>
    if i = 0 then 1000000000000 else
    if i = 1 then 642480492501 else
    if i = 2 then 642480492501 else
    if i = 3 then 412781183244 else
    0

def left3 : Table := decode fun i =>
    if i = 0 then 4009 else
    if i = 1 then 3208 else
    if i = 2 then 4099 else
    if i = 3 then 3281 else
    0

def right3 : Table := decode fun i =>
    if i = 0 then 4648 else
    if i = 1 then 3352 else
    if i = 2 then 2552 else
    if i = 3 then 4100 else
    0

def caps3 : ListN := fun i =>
    if i = 0 then 5835635946771281 else
    if i = 1 then 8800349594266712 else
    if i = 2 then 10524204234311383 else
    if i = 3 then 12590701697349331 else
    0

theorem reject3 : Reject 4 103313168300000000000 signs1 rows3 rows3 :=
  boxes (Y := left3) (X := right3) (u := caps3) (by decide +kernel) (by decide +kernel)

def rows4 : ListN := fun i =>
    if i = 0 then 986060298082 else
    if i = 1 then 635336163692 else
    if i = 2 then 642157537617 else
    if i = 3 then 383659470619 else
    0

def cols4 : ListN := fun i =>
    if i = 0 then 979904667991 else
    if i = 1 then 633219981351 else
    if i = 2 then 654295466653 else
    if i = 3 then 433972497337 else
    0

def caps4 : ListN := fun i =>
    if i = 0 then 5619717630673478 else
    if i = 1 then 8778703721227741 else
    if i = 2 then 10342451106209789 else
    if i = 3 then 12435108903064828 else
    0

theorem reject4 : Reject 4 103313168300000000000 signs1 rows4 cols4 :=
  boxes (Y := left3) (X := right3) (u := caps4) (by decide +kernel) (by decide +kernel)

def rows5 : ListN := fun i =>
    if i = 0 then 1007983657686 else
    if i = 1 then 642330580148 else
    if i = 2 then 638232755568 else
    if i = 3 then 417556951437 else
    0

def cols5 : ListN := fun i =>
    if i = 0 then 967689228085 else
    if i = 1 then 664520879067 else
    if i = 2 then 635903436823 else
    if i = 3 then 418596127337 else
    0

def caps5 : ListN := fun i =>
    if i = 0 then 5930665285161215 else
    if i = 1 then 8852018998976979 else
    if i = 2 then 10339323599874492 else
    if i = 3 then 12576045933332001 else
    0

theorem reject5 : Reject 4 103313168300000000000 signs1 rows5 cols5 :=
  boxes (Y := left3) (X := right3) (u := caps5) (by decide +kernel) (by decide +kernel)

def rows6 : ListN := fun i =>
    if i = 0 then 1009530782255 else
    if i = 1 then 652312807540 else
    if i = 2 then 653821524187 else
    if i = 3 then 427115233052 else
    0

def cols6 : ListN := fun i =>
    if i = 0 then 1006081410662 else
    if i = 1 then 661977365057 else
    if i = 2 then 615905155153 else
    if i = 3 then 402252286695 else
    0

def caps6 : ListN := fun i =>
    if i = 0 then 5926702233574699 else
    if i = 1 then 8867899530930795 else
    if i = 2 then 10672413816123831 else
    if i = 3 then 12661276745738716 else
    0

theorem reject6 : Reject 4 103313168300000000000 signs1 rows6 cols6 :=
  boxes (Y := left3) (X := right3) (u := caps6) (by decide +kernel) (by decide +kernel)

def signs7 : Table := decode fun i =>
    if i = 0 then 4100 else
    if i = 1 then 3936 else
    if i = 2 then 2640 else
    if i = 3 then 4080 else
    0

def left7 : Table := decode fun i =>
    if i = 0 then 4009 else
    if i = 1 then 3361 else
    if i = 2 then 3289 else
    if i = 3 then 2462 else
    0

def right7 : Table := decode fun i =>
    if i = 0 then 4900 else
    if i = 1 then 3460 else
    if i = 2 then 4756 else
    if i = 3 then 4100 else
    0

theorem reject7 : Reject 4 103313168300000000000 signs7 rows1 rows1 :=
  boxes (Y := left7) (X := right7) (u := caps1) (by decide +kernel) (by decide +kernel)

def cols8 : ListN := fun i =>
    if i = 0 then 566458466000 else
    if i = 1 then 566458466000 else
    if i = 2 then 566458466000 else
    if i = 3 then 1000000000000 else
    0

def left8 : Table := decode fun i =>
    if i = 0 then 4009 else
    if i = 1 then 3361 else
    if i = 2 then 3289 else
    if i = 3 then 3938 else
    0

def right8 : Table := decode fun i =>
    if i = 0 then 3260 else
    if i = 1 then 3460 else
    if i = 2 then 3116 else
    if i = 3 then 4100 else
    0

theorem reject8 : Reject 4 103313168300000000000 signs7 rows1 cols8 :=
  boxes (Y := left8) (X := right8) (u := caps1) (by decide +kernel) (by decide +kernel)

end CondensedApex.Rejection
