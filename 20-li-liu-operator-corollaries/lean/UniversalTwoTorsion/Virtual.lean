import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace UniversalTwoTorsion.Virtual

/-- Interleaved bits, by direction (-1,5,2), first component in even positions. -/
def symp (x y : ℕ) : ℕ :=
  ((x &&& (y >>> 1)) ^^^ (y &&& (x >>> 1)) ^^^
   ((x >>> 2) &&& (y >>> 5)) ^^^ ((y >>> 2) &&& (x >>> 5)) ^^^
   ((x >>> 3) &&& (y >>> 4)) ^^^ ((y >>> 3) &&& (x >>> 4))) &&& 1

def rows (x y z : ℕ) : List ℕ :=
  [0,x,y,x ^^^ y,z,x ^^^ z,y ^^^ z,x ^^^ y ^^^ z]

def mask (xs : List ℕ) : ℕ := xs.foldr (fun x m => (1 <<< x) ||| m) 0

/-- Choose the least nonzero element, then the least outside each span. -/
def second (x y : ℕ) : Bool := x < y && y < x ^^^ y && symp x y == 0

def third (x y z : ℕ) : Bool :=
  y < z && z < x ^^^ z && z < y ^^^ z && z < x ^^^ y ^^^ z &&
  symp x z == 0 && symp y z == 0

def catalogue : List (List ℕ) :=
  (List.range 64).flatMap fun x =>
    if x == 0 then [] else
    ((List.range 64).filter (second x)).flatMap fun y =>
    ((List.range 64).filter (third x y)).map (rows x y)

def lag := catalogue.map mask

set_option maxRecDepth 8000
set_option maxHeartbeats 6000000

def validRows (r : List ℕ) : Bool :=
  r.length == 8 && decide r.Nodup && r.contains 0 &&
    r.all (fun x => x < 64 && r.all (fun y => symp x y == 0 && r.contains (x ^^^ y)))

theorem catalogue_size : lag.length = 135 ∧ lag.Nodup ∧
    catalogue.all validRows = true := by decide +kernel

#print axioms catalogue_size

/-- The square class of a nonzero integer represented modulo 2^24.
    After removing powers of two, the odd part modulo eight determines
    the first two bits. A sentinel handles a zero residue. -/
def strip (n : ℕ) : ℕ → ℕ
  | 0 => 64
  | r+1 => if n % 2 == 0 then strip (n >>> 1) r ^^^ 16 else
    ((n >>> 1) &&& 1) ||| ((((n >>> 1) ^^^ (n >>> 2)) &&& 1) <<< 2)

def sc (n : ℕ) := strip (n % 16777216) 22

def extra (ν t : ℕ) : List ℕ :=
  if ν == 1 then [12,28] else
    [5] ++ (if 2 ≤ t then [8,24] else []) ++ (if t == 4 then [16] else []) ++
    (if 6 ≤ t && t % 2 == 0 then [32] else [])

def generators (ν t u D : ℕ) : List ℕ :=
  let K := D <<< ν
  let H := u * K <<< t
  [sc (H*K) ||| (sc (16777216 - H) <<< 1), sc H ||| (sc (H*(H-K)) <<< 1)] ++
    (extra ν t).filterMap fun x =>
      let a := sc x
      let b := sc (16777216 + x - 4*H)
      let c := sc (16777216 + x - 4*K)
      if a ^^^ b ^^^ c == 0 then some (a ||| (b <<< 1)) else none

def spanMask (g : List ℕ) : ℕ :=
  mask (g.foldl (fun s x => s ++ s.map (x ^^^ ·)) [0])

def odds := [1,3,5,7]
def actual (ν t u : ℕ) : List ℕ := odds.map (fun D => spanMask (generators ν t u D))

def A := spanMask [3,4,8]
def B := spanMask [3,20,40]
def C := spanMask [3,16,32]
def CJ := spanMask [3,24,36]

def hits (w s : ℕ) : Bool := 1 < w &&& s

def exceptional (ν t : ℕ) : Bool := ν == 1 && 3 ≤ t && t % 2 == 1
def useC (ν t u : ℕ) : Bool := exceptional ν t && (u == 1 || u == 7)
def target (ν t : ℕ) : ℕ := if exceptional ν t then B else A

def predicted (ν t : ℕ) : ℕ :=
  if t == 1 then (if ν == 0 then 15 else 11)
  else if ν == 0 && t == 4 then 39 else 23

def check (ν t u : ℕ) : Bool :=
  let real := actual ν t u
  let bad := lag.filter (fun w => real.all (hits w))
  real.all lag.contains && bad.length == predicted ν t &&
    (if useC ν t u then real.contains C && real.contains CJ
    else bad.all (fun w => hits w (target ν t)))

theorem table : [A,B,C,CJ].all lag.contains = true ∧
    [0,1].all (fun ν => [1,2,3,4,5,6,7].all (fun t => odds.all (check ν t))) = true := by
  decide +kernel

#print axioms table

end UniversalTwoTorsion.Virtual
