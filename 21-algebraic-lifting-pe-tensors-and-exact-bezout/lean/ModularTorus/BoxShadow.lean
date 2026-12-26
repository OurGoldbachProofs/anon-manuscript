import Init

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ModularTorus.BoxShadow

def ternary : List Nat :=
  [1362703076512771829023008,
   1816937435350362438697344,
   1381624247926600810776576,
   2044046832548943665258496,
   2119752270791497134342144,
   2068396534907659693326336,
   2380072725099224852594688,
   1381629508131004694396928,
   2044054614769157630066688,
   2119760341242089394143232,
   2072436371889901101121536,
   2384721304640434143756288,
   2413129290725602841591808,
   2072444246755594148511744,
   2384730366129724773629952,
   2417842415857221494636544]

def binary : List Nat :=
  [9259542123273814144,
   9799982325021313024,
   11529390970613309440,
   13835269164735971328,
   9838113388281462784,
   11574251045037015040,
   13889101254044418048,
   12249790989299875840,
   14699749187159851008,
   17293822573129236480,
   9838263503687778304,
   11574427651397386240,
   13889313181676863488,
   12249977903424471040,
   14699973484109365248,
   17294086451893370880,
   12297641732488560640,
   14757170078986272768,
   17361376563513262080,
   18374686479671623680]

def compress (x m s : Nat) : Nat := (x &&& m) + ((x >>> s) &&& m)

def mass (v : Nat) : Nat :=
  let a1 := compress v 113427455640312821154458202477256070485 1
  let a2 := compress a1 68056473384187692692674921486353642291 2
  let a4 := compress a2 20016609818878733144904388672456953615 4
  let a8 := compress a4 1324055902416102970674609367438786815 8
  let a16 := compress a8 5192217631581220737344928932233215 16
  let a32 := compress a16 79228162495817593524129366015 32
  let a64 := compress a32 18446744073709551615 64
  a64

def verify (bound : Nat) : List Nat → Nat → Nat → Bool
  | _, 0, x => decide (bound ≤ mass x)
  | [], _+1, _ => true
  | a :: xs, k+1, x =>
      verify bound xs k (x ||| a) && verify bound xs (k+1) x

inductive Selection : List Nat → Nat → Nat → Nat → Prop where
  | done (l : List Nat) (x : Nat) : Selection l 0 x x
  | keep {l : List Nat} {k x y a : Nat} :
      Selection l k (x ||| a) y → Selection (a :: l) (k+1) x y
  | drop {l : List Nat} {k x y a : Nat} :
      Selection l (k+1) x y → Selection (a :: l) (k+1) x y

theorem sound {l : List Nat} {k x y bound : Nat} (s : Selection l k x y)
    (h : verify bound l k x = true) : bound ≤ mass y := by
  induction s with
  | done => simpa [verify] using h
  | keep _ ih => exact ih (Bool.and_eq_true_iff.mp h).1
  | drop _ ih => exact ih (Bool.and_eq_true_iff.mp h).2

theorem four_masks {y : Nat} (s : Selection ternary 4 0 y) : 35 ≤ mass y :=
  sound s (by decide +kernel)

theorem six_masks {y : Nat} (s : Selection binary 6 0 y) : 21 ≤ mass y :=
  sound s (by decide +kernel)

end ModularTorus.BoxShadow
