import TwistCompatibility.Elliptic.Boundary.IncidenceCheck

namespace TwistCompatibility.Elliptic.Boundary
abbrev Codes := List Nat
abbrev Profile := List Codes

/-- Integer square class at two for the finite input range. Value 8 signals
a vanishing argument or a valuation outside the chosen 30-bit range. -/
def squareClass (x : Int) : Nat :=
  let v := Nat.gcd x.natAbs (2^30)
  if v == 2^30 then 8 else
    (if v &&& 0x2AAAAAAA == 0 then 0 else 4) + ((x / (v : Int)) % 8).toNat / 2

def pairCode (x y : Int) : Nat := squareClass x + 8 * squareClass y

def adjoin (x : Nat) (s : Codes) : Codes :=
  if s.contains x then s else s ++ s.map (fun y => y ^^^ x)

def candidates (v t : Nat) : Codes :=
  if v == 1 then [12,28] else
  [5] ++ (if 2 ≤ t then [8,24] else []) ++
    (if t == 4 then [16] else []) ++ (if t == 6 then [32] else [])

/-- The two torsion images followed by the ordinary points that pass
the square-class equation. The ordinary-point list stores four times x. -/
def generators (v t u d : Nat) : Codes :=
  let k : Int := (d : Int) * 2^v
  let h : Int := k * u * 2^t
  [pairCode (h*k) (-h),pairCode h (h*(h-k))] ++
    (candidates v t).filterMap (fun (z : Nat) =>
      let x := (z : Int)
      let a := squareClass x
      let b := squareClass (x-4*h)
      let c := squareClass (x-4*k)
      if a ^^^ b ^^^ c == 0 then some (a+8*b) else none)

def dyadic (v t u d : Nat) : Codes :=
  (generators v t u d).foldr adjoin [0]

def units : Codes := [1,3,5,7]

/-- Argument i = 56v + 8(t-1) + 2((u-1)/2) + order, with 0 ≤ i < 112. -/
def profile (i : Nat) : Profile :=
  let bases := units.map (dyadic (i / 56) (i / 8 % 7 + 1) (2*(i / 2 % 4)+1))
  [128, 64+128*(i%2)].flatMap fun h => bases.map (adjoin h)

def goodSpace (s : Codes) : Bool :=
  s.length == 16 && s.all (fun x => x < 256) && s.contains 0 && s.eraseDups.length == 16

def pairwiseZero : Codes → Bool
  | [] => true
  | x::xs => xs.all (fun y => !ox x y) && pairwiseZero xs

def dyadicOK (j : Nat) : Bool :=
  units.all fun d =>
    let l := dyadic (j / 28) (j / 4 % 7 + 1) (2*(j%4)+1) d
    l.length == 8 && l.all (fun x => x < 64) && l.eraseDups.length == 8 && pairwiseZero l

def goodProfile (a : Profile) : Bool := a.length == 8 && a.all goodSpace

def column (x : Nat) : Nat := (table[x]?.getD (0,0)).2

def bad (s : Codes) : Nat := atLeast 3 (s.map fun x => (x,column x))

def allowed : List Nat → Nat → Nat
  | [], _ => 2^2295-1
  | x::xs, m =>
     let t := allowed xs (m/2)
     if m % 2 == 0 then x &&& t else t

def mass (m : Nat) := ((List.range 8).filter fun i => m.testBit i).length

def hit (s : Codes) : Nat := s.foldr (fun x y => column x ||| y) 0

def rejected (T : Profile) : Nat := (T.map hit).foldr (· &&& ·) (2^2295-1)

def firstTests : List Profile :=
  [3,24,27].flatMap (fun l => [[adjoin l (adjoin 2 [0,16])],
                              [adjoin l (adjoin 6 [0,48])]]) ++
  [64,128,192].map (fun l => [adjoin l (adjoin 2 [0,16])]) ++
  [[adjoin 27 (adjoin 4 [0,32]),adjoin 27 (adjoin 20 [0,34])],
   [adjoin 27 (adjoin 4 [0,32]),adjoin 27 (adjoin 6 [0,50])]]

def e (x : Nat) : Nat :=
  ((x &&& 1) ||| ((x >>> 2) &&& 2)) ^^^ (x >>> 6)

def f (x a b : Nat) : Nat :=
  let r := ((x >>> 1) &&& 1) ||| ((x >>> 3) &&& 2)
  let c := ((x >>> 2) &&& 1) ||| ((x >>> 4) &&& 2)
  r ^^^ (e x) ^^^ (x >>> 6) ^^^ (a * (x >>> 6)) ^^^ (b * c)

def eligible (s : Codes) : Bool :=
  s.all (fun x => s.all fun y => !ox x y) &&
  s.any (fun x => e x != 0) &&
  [0,1].all (fun a => [0,1].all fun b =>
    (s.all fun x => e x != 0 || f x a b != 0) &&
    s.any (fun x => f x a b != 0) && s.any (fun x => e x != f x a b))

def selected : Profile :=
  [[9,38,47],[9,42,35],[9,28,21],[49,52,5],[11,139,128],[25,153,128],
   [33,30,63],[25,64,89],[64,75,11],[25,217,192],[11,203,192]]

def tests : List Profile :=
  (firstTests.map (fun t => t.map (fun s => s.erase 0))) ++ selected.map (fun s => [s])

def rejects : List Nat := tests.map rejected

def checkMask (b : List Nat) (m : Nat) : Bool :=
  if 6 ≤ mass m then true else
    let w := allowed b m
    (((m == 103 || m == 118) && (w &&& column 36 == w)) ||
      rejects.any fun r => (w &&& r) == w)

def checkProfile (a : Profile) : Bool := (List.range 256).all (checkMask (a.map bad))

end TwistCompatibility.Elliptic.Boundary
