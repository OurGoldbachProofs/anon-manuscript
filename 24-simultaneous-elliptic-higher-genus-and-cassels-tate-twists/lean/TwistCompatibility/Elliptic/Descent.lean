import TwistCompatibility.Genus2.Curves.Encoding

namespace TwistCompatibility.Elliptic.Descent
open TwistCompatibility.Genus2.Curves (rank)

structure Curve where
  H : Int
  K : Int
  ps : List Nat

/-- Binary modular powering. A failed fuel check returns a value outside the residue interval. -/
def power (p a : Nat) : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => p
  | n+1, m+1 =>
    let u := power p a n ((m+1)/2)
    if u == p then p else u*u*(if m%2 == 0 then a else 1) % p

def unit (p : Nat) (u : Int) : Nat :=
  if p == 2 then (u % 8).toNat / 2
  else
    let x := power p (u % p).toNat 32 ((p-1)/2)
    if x == 1 then 0 else if x == p-1 then 1 else 32

def strip (p : Nat) : Nat → Int → Nat
  | 0, _ => 32
  | n+1, a =>
    if a % p == 0 then (if p == 2 then 4 else 2) ^^^ strip p n (a / p)
    else unit p a

def sc (p : Nat) (a : Int) := strip p 48 a

def radix (p : Nat) := if p == 2 then 8 else 4

def pack (p : Nat) (x y : Int) := sc p x + radix p * sc p y

def hilbert (p x y : Nat) :=
  let a := x % 2
  let b := y % 2
  let v := x / 2
  let w := y / 2
  if p == 2 then (a*b) ^^^ ((a ^^^ (v%2))*(w/2)) ^^^ ((b ^^^ (w%2))*(v/2))
  else (a*w) ^^^ (v*b) ^^^ (v*w*(p/2%2))

def cross (p x y : Nat) :=
  hilbert p (x % radix p) (y / radix p) ^^^ hilbert p (y % radix p) (x / radix p)

def torsion (p : Nat) (h k : Int) := [pack p (h*k) (-h), pack p h (h*(h-k))]

def trials (h k : Int) : List Int :=
  if k % 2 == 0 then [12,28]
  else [5] ++ (if h % 4 == 0 then [8,24] else []) ++
    (if h % 32 == 16 then [16] else []) ++
    (if h % 64 == 0 && sc 2 h < 4 then [32] else [])

def dyadic (h k : Int) : List Nat :=
  torsion 2 h k ++ (trials h k).filterMap fun x =>
    let a := sc 2 x
    let b := sc 2 (x-4*h)
    let c := sc 2 (x-4*k)
    if a ^^^ b ^^^ c == 0 then some (a+8*b) else none

/-- Return the first two coordinates in the original root order. -/
def permute (j x y : Nat) : Nat :=
  if j == 0 then x + 4*y else if j == 1 then x + 4*(x ^^^ y) else (x ^^^ y) + 4*x

def collision (p j : Nat) (b c : Int) :=
  let a := if sc p b ≥ 2 || sc p (-c) != 0
    then permute j (sc p (b*c)) (sc p (-b)) else permute j 2 2
  [permute j 1 1, a]

def odd (p : Nat) (h k : Int) : List Nat :=
  if h % p == 0 then
    if k % p == 0 then torsion p h k else collision p 0 h k
  else if k % p == 0 then collision p 1 k h
  else collision p 2 (k-h) (-h)

def isotropic (p : Nat) (L : List Nat) : Bool :=
  rank L == (if p == 2 then 3 else 2) &&
  L.all fun x => x < radix p ^ 2 && L.all fun y => cross p x y == 0

def nonsquare (p : Nat) : Int :=
  if p == 937 || p == 313 || p == 1091137 then 5
  else if p == 7 || p == 31 || p == 17458183 || p % 8 == 1 then 3 else 2

def src (c : Curve) : List Int := -1 :: 2 :: c.ps.map Int.ofNat

def project (c : Curve) (p w : Nat) : Nat :=
  (src c).foldr (fun a y =>
    let z := sc p a
    cross p z w + 2*cross p (radix p*z) w + 4*y) 0

def realRow (h k : Int) : Nat :=
  if h > 0 && k > 0 then 1 else if h < k then 2 else 3

def boundaryRows (c : Curve) (l : Nat) : List Nat :=
  let u : Int := Int.ofNat (2*(l%4)+1)
  let sign : Int := if l < 4 then 1 else -1
  realRow (sign*c.H) (sign*c.K) :: (dyadic (u*c.H) (u*c.K)).map (project c 2)

def oddRows (c : Curve) (z : Nat) : List Nat :=
  c.ps.flatMap fun p =>
    let u := if z.testBit (c.ps.idxOf p) then nonsquare p else 1
    (odd p (u*c.H) (u*c.K)).map (project c p)

def rows (c : Curve) (l z : Nat) := boundaryRows c l ++ oddRows c z

def dim (c : Curve) := 2*(2+c.ps.length)
def score (c : Curve) (l z : Nat) := dim c - rank (rows c l z)
def choices (c : Curve) := List.range (2^c.ps.length)
def labels := List.range 8

def valid (c : Curve) : Bool :=
  (c.ps.all fun p =>
    sc p (nonsquare p) == 1 &&
    [1,nonsquare p].all fun u => isotropic p (odd p (u*c.H) (u*c.K))) &&
  ([1,3,5,7] : List Int).all (fun u => isotropic 2 (dyadic (u*c.H) (u*c.K))) &&
  labels.all (fun l => (boundaryRows c l).all (· < 2^dim c)) &&
  (choices c).all (fun z => (oddRows c z).all (· < 2^dim c))

def minimum (c : Curve) (l : Nat) :=
  ((choices c).map (score c l)).foldr min (dim c)

def mask (c : Curve) : Nat :=
  labels.foldr (fun l m => (if minimum c l ≤ 1 then 1 else 0) + 2*m) 0

def first : Curve := ⟨16,2,[7]⟩
def second : Curve := ⟨-64,-2,[31]⟩
def third : Curve := ⟨130,5,[5,13]⟩
def fourth : Curve := ⟨27588,3762,[3,11,19]⟩

end TwistCompatibility.Elliptic.Descent
