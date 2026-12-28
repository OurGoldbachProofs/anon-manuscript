import Mathlib.Data.Nat.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ConwayThrackleFigureEightSystems
namespace PathCheck

structure Pattern where
  n : Nat
  starts : Nat
  slots : Nat
  colours : Nat
  turns : Nat
  faces : Nat
  roots : Nat
  labels : Nat
  levels : Nat

def byte (b i : Nat) := (b >>> (8*i)) % 256

def each (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => p n && each p n

variable (P : Pattern)

def start (i : Nat) := byte P.starts i
def slot (i j : Nat) := byte P.slots (i*P.n+j)
def pos (i j : Nat) := slot P i j / 2
def plus (i j : Nat) := slot P i j % 2 == 1
def turn (i : Nat) := byte P.turns i
def sep (i j : Nat) : Bool := i+1 < j || j+1 < i

def vertex (i : Nat) : Bool :=
  let x := start P i
  let count := if i == 0 || i+1 == P.n then P.n-2 else P.n-3
  start P (i+1) == x+2*(count+1) &&
  (if i == 0 then x == 0 && turn P x == x
   else turn P x == x-1 && turn P (x-1) == x)

def pair (i j : Nat) : Bool :=
  let x := start P i + 2*pos P i j
  let y := start P j + 2*pos P j i
  let p := plus P i j
  if sep i j then
    0 < pos P i j && x < start P (i+1) && p != plus P j i &&
    turn P x == (if p then y else y-1) &&
    turn P (x-1) == (if p then y-1 else y) &&
    each (fun k => k == j || pos P i k != pos P i j) P.n
  else slot P i j == 0

def valid : Bool :=
  3 ≤ P.n && each (vertex P) P.n &&
  turn P (start P P.n-1) == start P P.n-1 &&
  each (fun i => each (pair P i) P.n) P.n

-- The apex a+1 has incident edges a and a+1.
def shade (a r z : Nat) : Bool :=
  (P.colours >>> ((a*P.n+r)*(P.n+1)+z)) % 2 == 1

def leg (i z r j : Nat) : Bool :=
  !sep i r || ((z == i) == decide (pos P i j < pos P i r))

def side (a r i : Nat) : Bool :=
  decide (pos P r a < pos P r i) ^^ decide (pos P r (a+1) < pos P r i)

def value (a r i k : Nat) : Bool :=
  let b := a+1
  let hit := fun j => sep i j && pos P i j < k
  shade P a r i ^^ (hit a && leg P a b r i) ^^
    (hit b && leg P b b r i) ^^ (hit r && side P a r i)

def external (a r i : Nat) : Bool := i != a && i != a+1 && i != r

def triangle (a r : Nat) : Bool :=
  if sep a r && sep (a+1) r then
    each (fun i => !external a r i ||
      (value P a r i P.n == shade P a r (i+1) &&
       each (fun j => !external a r j || !sep i j || j ≤ i ||
         value P a r i (pos P i j) == value P a r j (pos P j i)) P.n)) P.n
  else true

def triangles : Bool := each (fun a => each (triangle P a) P.n) (P.n-1)

-- The ranks increase on the left bank, at the head, on the right and at the tail.
def rank (r i z : Nat) : Nat :=
  if sep i r then
    if (i == z) == plus P i r then pos P r i else 2*P.n-pos P r i
  else if i == r+1 then P.n else 2*P.n

def inside (a x b : Nat) : Int :=
  if (decide (a < x) ^^ decide (x < b) ^^ decide (b < a)) then 0 else 1

def signed (r z w i j : Nat) : Int :=
  if sep i j && leg P i z r j && leg P j w r i then
    if plus P i j then 1 else -1
  else 0

def free (r z : Nat) : Bool := z != r && z != r+1

def cut (r z w : Nat) : Bool :=
  if z < w && free r z && free r w then
    let m := signed P r z w
    let f := fun j => inside (rank P r (z-1) z) (rank P r j w) (rank P r z z)
    m (z-1) (w-1) + m (z-1) w + m z (w-1) + m z w == f (w-1) - f w
  else true

-- Degree at most two makes cyclic order automatic.
def cuts : Bool :=
  each (fun r => each (fun i => each (fun j => cut P r (i+1) (j+1)) (P.n-1))
    (P.n-1)) P.n

def face (i : Nat) : Bool :=
  let j := turn P (i ^^^ 1)
  let c := byte P.labels i
  let u := byte P.roots (c-1)
  0 < c && c ≤ P.faces && j < start P P.n && byte P.labels j == c &&
    (j == u || byte P.levels j == byte P.levels i + 1)

def root (i : Nat) : Bool :=
  let u := byte P.roots i
  u < start P P.n && byte P.labels u == i+1 && byte P.levels u == 0

def torus : Bool :=
  let c := (P.n-1)*(P.n-2)/2
  start P P.n == 2*(P.n+2*c) && P.n+1+c+P.faces == P.n+2*c &&
  each (face P) (start P P.n) && each (root P) P.faces

def path5 : Pattern :=
  ⟨5,
   37495400957952,
   385745819153845559850324243719646159367707259304214528,
   797233385318267669905909219328,
   979606080549796406621779019668185665769556595287624593749853090207495303032280576,
   5,
   25853952512,
   89276608988996346093555992147057040750393158909689165481698427749922749768925441,
   148678413667947701980001393661465198866022794051787143694021176895262262734882560⟩

def path6 : Pattern :=
  ⟨6,
   14683024743598592,
   267597332779373255855403807013493250907682408080565704100015928573169089621721088,
   183899464903907471878113918254208695511877531126376431616,
   33796799889696181800290359596412107969621713428281548418813985637389612967261565419322164599622299658768131934992700852802816,
   9,
   314533940072292811264,
   4645487783468865692488053620600352702859501064017050358836415454887748790509726973249489157868662569921219418731785331278081,
   1988463693920002455589014728647819644740128109103411724443138906502467868599447707585005429937761643543018754197682093295104⟩

set_option maxRecDepth 3000 in
set_option maxHeartbeats 2000000 in
theorem five :
    path5.n = 5 ∧ valid path5 = true ∧ triangles path5 = true ∧
    cuts path5 = true ∧ torus path5 = true := by
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxRecDepth 3000 in
set_option maxHeartbeats 2000000 in
theorem six :
    path6.n = 6 ∧ valid path6 = true ∧ triangles path6 = true ∧
    cuts path6 = true ∧ torus path6 = true := by
  repeat' apply And.intro
  all_goals decide +kernel

end PathCheck
end ConwayThrackleFigureEightSystems
