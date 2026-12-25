import Init

namespace TwistCompatibility.Genus2.Curves

/-- Eliminate the top set bit of a pivot. -/
def clearPivot (x y : Nat) : Nat :=
  if y.testBit x.log2 then y ^^^ x else y

def eliminate : Nat → List Nat → Nat
  | 0, _ => 0
  | _ + 1, [] => 0
  | n + 1, x :: l =>
    if x == 0 then eliminate n l else 1 + eliminate n (l.map (clearPivot x))

def rank (l : List Nat) : Nat := eliminate l.length l

def half (p : Nat) : Nat := if p == 0 then 2 else if p == 2 then 6 else 4

def parity (x : Nat) : Nat :=
  let y := x ^^^ (x >>> 8)
  let z := y ^^^ (y >>> 4)
  let q := z ^^^ (z >>> 2)
  (q ^^^ (q >>> 1)) &&& 1

def weil (x : Nat) : Nat := x ^^^ (15 * parity x)

/-- Tensor of the Weil matrix and the local Hilbert pairing.
The bit layers are ordered by the binary digits of the scalar code. -/
def dual (p x : Nat) : Nat :=
  let u := x &&& 15
  let v := x >>> 4
  if p == 0 then weil u
  else if p == 2 then
    let b := v &&& 15
    let c := v >>> 4
    weil (u ^^^ c) + 16 * weil c + 256 * weil (u ^^^ b)
  else weil v + 16 * weil (u ^^^ (if p % 4 == 3 then v else 0))

def lagrangian (p : Nat) (L : List Nat) : Bool :=
  L.length == half p && rank L == half p &&
  L.all fun x => x < 2^(2*half p) && L.all fun y => parity (dual p x &&& y) == 0

def unitCode (p : Nat) (u : Int) : Nat :=
  if p == 2 then (u % 8).toNat / 2
  else if (u % p).toNat ^ ((p-1)/2) % p == 1 then 0 else 1

/-- A sentinel outside the code range catches running out of divisions. -/
def scalarAux (p : Nat) : Nat → Int → Nat
  | 0, _ => 16
  | n + 1, a =>
    if a % p == 0 then (if p == 2 then 4 else 2) ^^^ scalarAux p n (a / p)
    else unitCode p a

def scalar (p : Nat) (a : Int) : Nat :=
  if p == 0 then (if a < 0 then 1 else 0) else scalarAux p 20 a

/-- Insert the three scalar digits in three consecutive four-bit layers. -/
def spread (x : Nat) : Nat := (x &&& 1) + (x &&& 2)*8 + (x &&& 4)*64

def pack (l : List Nat) : Nat :=
  ((l.take 4).map spread).foldr (fun x y => x + 2*y) 0

structure Point where
  num : Int
  den : Int
  a : Int
  b : Int
  c : Int
  k : Int

structure Curve where
  roots : List Int
  lead : Int
  active : List Nat
  old : List Nat

/-- Clearing the five denominators introduces one extra factor of the denominator. -/
def rhs (C : Curve) (d : Int) (w : Point) : Int :=
  C.lead * d * w.den * (C.roots.map (fun a => w.num - w.den*a)).prod

/-- For a finite place the polynomial in the correction is X²+cX−pk.
The derivative c is invertible even at 2. -/
def pointOK (C : Curve) (p : Nat) (d : Int) (w : Point) : Bool :=
  w.den != 0 && if p == 0 then rhs C d w == 0
  else (w.c % p != 0 && w.b^2*w.c == 2*w.a*w.b &&
        rhs C d w == w.a^2 + w.b^2 * p * w.k)

def sumBits (l : List Nat) : Nat := l.foldr (· ^^^ ·) 0

def classes (C : Curve) (p : Nat) (d : Int) (w : Point) : List Nat :=
  let r := C.roots.map fun a => w.num - w.den*a
  let f := scalar p (C.lead * d) ^^^ scalar p w.den
  let ys := r.map fun a => if a == 0 then 0 else f ^^^ scalar p a
  r.zipWith (fun a y => if a == 0 then sumBits ys else y) ys

structure Chart where
  p : Nat
  d : Int
  pts : List Point
  rows : List Nat

def Chart.valid (C : Curve) (l : Chart) : Bool :=
  l.d != 0 && lagrangian l.p l.rows &&
  (l.pts.all fun w =>
    let y := classes C l.p l.d w
    pointOK C l.p l.d w && sumBits y == 0 && y.all (· < 8)) &&
  let us := l.pts.map fun w => pack (classes C l.p l.d w)
  us.length == half l.p && rank us == half l.p &&
  rank (us ++ l.rows) == half l.p

def codes (p : Nat) := if p == 0 then 2 else if p == 2 then 8 else 4

def cover (C : Curve) (table : List Chart) : Bool :=
  table.all (Chart.valid C) &&
  (0 :: 2 :: C.old).all fun p =>
    ((table.filter fun t => t.p == p).map fun t => scalar p t.d) == List.range (codes p)

def localRows (table : List Chart) (p z : Nat) : List Nat :=
  ((table.filter fun t => t.p == p).map Chart.rows)[z]?.getD []

def restrictScalar (x e : Nat) : Nat :=
  let a := if e.testBit 0 then x &&& 15 else 0
  let b := if e.testBit 1 then (x >>> 4) &&& 15 else 0
  let c := if e.testBit 2 then (x >>> 8) &&& 15 else 0
  a ^^^ b ^^^ c

/-- One dual equation on four copies of each of −1, 2, and the odd primes. -/
def project (ps : List Nat) (p x : Nat) : Nat :=
  let y := dual p x
  let src : List Int := -1 :: 2 :: ps.map Int.ofNat
  src.foldr (fun a z => restrictScalar y (scalar p a) + 16*z) 0

def rows (ps : List Nat) (table : List Chart) (key : Nat → Nat) : List Nat :=
  (0 :: 2 :: ps).flatMap fun p => (localRows table p (key p)).map (project ps p)

/-- The unreduced matrix includes all the old places, even if their unit twists coincide. -/
def whole (C : Curve) (table : List Chart) (d : Int) : Nat :=
  4 * (C.old.length + 2) - (rank (rows C.old table (fun p => scalar p d)) + 4)

def exceptions (C : Curve) (table : List Chart) : List Nat :=
  (2 :: C.old).flatMap fun (p : Nat) => [whole C table (Int.ofNat p), whole C table (-(p : Int))]

def binaryRows (C : Curve) (table : List Chart) (z : Nat) : List Nat :=
  rows C.active table fun p =>
    if p == 0 then z &&& 1 else if p == 2 then (z >>> 1) &&& 3
    else (z >>> (3 + C.active.idxOf p)) &&& 1

def excess (C : Curve) (table : List Chart) (z : Nat) : Nat :=
  4 * (C.active.length + 2) - rank (binaryRows C table z)

def census (C : Curve) (table : List Chart) : List Nat :=
  (List.range (8*2^C.active.length)).map (excess C table)

def tau (x : Nat) : Nat :=
  let w := (x >>> 2) &&& 1
  ((x &&& 1)*2 + ((x >>> 1) &&& 1) + 8 * parity x) ^^^ (w*15)

def plane (p : Nat) : List Nat :=
  (List.range (half p / 2)).flatMap fun j => [3 <<< (4*j), 8 <<< (4*j)]

def stable (p : Nat) (L : List Nat) : Bool :=
  let act := fun x => ((List.range (half p / 2)).map
    (fun j => tau ((x >>> (4*j)) &&& 15))).foldr (fun a b => a + 16*b) 0
  rank (L ++ L.map act) == half p && rank (plane p ++ L) ≤ half p + half p / 2

def surplus (p : Nat) (L : List Nat) : Nat :=
  half p + half p / 2 - rank (plane p ++ L)

/-- Coordinates in the basis 1,ω of the quadratic extension, with ω²=1+ω. -/
def timesOmega (n v : Nat) : Nat :=
  let a := v % (2^n)
  let b := v >>> n
  b + ((a ^^^ b) <<< n)

def rankFour (n : Nat) (l : List Nat) : Nat :=
  rank (l ++ l.map (timesOmega n))

def lin (cols : List Nat) (x : Nat) : Nat :=
  sumBits ((List.range cols.length).map fun i => if x.testBit i then cols[i]! else 0)

def graph (A : List Nat) : List Nat :=
  (List.range 4).map fun i => (16 <<< i) + A[i]!

def endGraph (table : List Chart) (p : Nat) (A N : List Nat) : Bool :=
  A.length == 4 && N.length == 4 && N.all (fun x => lin N x == 0) &&
  rank (graph A ++ localRows table p 0) == 4 &&
  let M := (List.range 4).map fun i => A[i]! ^^^ (1 <<< i) ^^^ N[i]!
  rank (graph M ++ localRows table p 1) == 4 &&
  rank ((List.range 4).map fun i => (1 <<< i) ^^^ N[i]!) == 4

/-- The parameter ω gives A + N + ω(I+N). -/
def omegaBlock (ps : List Nat) (p : Nat) (A N : List Nat) : List Nat :=
  let n := 4 * (ps.length + 2)
  (List.range 4).map fun i =>
    project ps p ((16 <<< i) + (A[i]! ^^^ N[i]!)) +
      (project ps p ((1 <<< i) ^^^ N[i]!) <<< n)

end TwistCompatibility.Genus2.Curves
