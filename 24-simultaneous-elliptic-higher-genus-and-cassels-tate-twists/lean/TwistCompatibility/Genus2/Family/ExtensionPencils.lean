import TwistCompatibility.Genus2.Family.ExtensionCurve

namespace TwistCompatibility.Genus2.Curves.Extension

open CurveF.Triple

/-- The two digits are coefficients of 1 and ω in that order. -/
def scale (n z x : Nat) : Nat :=
  (if z.testBit 0 then x else 0) ^^^ (if z.testBit 1 then timesOmega n x else 0)

def square (z : Nat) : Nat := z ^^^ (z >>> 1)

/-- Projected coefficients give the graph A + z I + z² N. -/
def fullBlock (ps : List Nat) (p : Nat) (A N : List Nat) (z : Nat) : List Nat :=
  let n := 4*(ps.length + 2)
  (Pencil.variableRows ps p A N).map fun t =>
    t.a ^^^ scale n z t.b ^^^ scale n (square z) t.c

/-- Common rows k,l; x,y in the first endpoint, u,v in the second.
The ordered quotient bases pair to the identity. -/
structure Plane where
  p : Nat
  k : Nat
  l : Nat
  x : Nat
  y : Nat
  u : Nat
  v : Nat

def planeCheck (t : List Chart) (b : Plane) : Bool :=
  let q := fun r s => parity (dual b.p r &&& s)
  Pencil.matchSpace [b.k,b.l,b.x,b.y] (localRows t b.p 0) &&
  Pencil.matchSpace [b.k,b.l,b.u,b.v] (localRows t b.p 1) &&
  rank [b.k,b.l,b.x,b.y,b.u,b.v] == 6 &&
  q b.x b.u == 1 && q b.y b.v == 1 && q b.x b.v == 0 && q b.y b.u == 0

def hPlanes : List Plane :=
  [⟨3,3,8,56,140,53,128⟩, ⟨5,3,8,54,132,48,128⟩, ⟨61,2,9,149,38,144,32⟩]

def dPlanes : List Plane :=
  [⟨3,2,9,149,41,144,36⟩, ⟨23,3,8,62,136,48,132⟩, ⟨47,7,10,77,24,19,67⟩]

theorem dual_bases :
    hPlanes.map Plane.p = CurveH.model.active ∧ dPlanes.map Plane.p = CurveD.model.active ∧
    hPlanes.all (planeCheck CurveH.charts) = true ∧
    dPlanes.all (planeCheck CurveD.charts) = true := by decide +kernel

/-- The quotient pencil ((1+z)I,zJ₂) uses the dual vectors in reversed order. -/
def pairBlock (ps : List Nat) (b : Plane) (z : Nat) : List Nat :=
  let n := 4*(ps.length + 2)
  let proj := project ps b.p
  let line := fun x y => scale n (1 ^^^ z) (proj x) ^^^ scale n z (proj y)
  [proj b.k,proj b.l,line b.x b.v,line b.y b.u]

def fixedBlock (E : Curve) (t : List Chart) (p z : Nat) :=
  (localRows t p z).map (project E.active p)

abbrev Block := List (List Nat)
abbrev Choices := List Block

def vary (f : Nat → List Nat) : Block := (List.range 4).map f

def fixed (E : Curve) (t : List Chart) (p : Nat) : Block :=
  (List.range (if p == 2 then 4 else 2)).map (fixedBlock E t p)

def small (E : Curve) (t : List Chart) (planes : List Plane) : Choices :=
  [fixed E t 0, fixed E t 2] ++ planes.map (fun b => vary (pairBlock E.active b))

def large (E : Curve) (t : List Chart) : Choices :=
  [fixed E t 0, fixed E t 2, fixed E t 3]

def hFamily := small CurveH.model CurveH.charts hPlanes
def dFamily := small CurveD.model CurveD.charts dPlanes

def gFamily := large CurveG.model CurveG.charts ++
  [fixed CurveG.model CurveG.charts 23,
   vary (fullBlock CurveG.model.active 47 CurveG.base47 CurveG.nil47)]

def fFamily := large CurveF.model CurveF.charts ++
  [vary (fullBlock CurveF.model.active 7 CurveF.base7 CurveF.nil7),
   vary (fullBlock CurveF.model.active 31 CurveF.base31 CurveF.nil31)]

def tripleFamily := large curve table ++
  [vary (fullBlock curve.active 7 baseSeven CurveF.nil7),
   vary (fullBlock curve.active 31 CurveF.base31 CurveF.nil31),
   vary (fullBlock curve.active 47 baseFortySeven nilFortySeven)]

def select (c : Choices) (z : List Nat) : List Nat :=
  (c.zipWith (fun b i => b[i]!) z).flatten

/-- Cartesian product with the last coordinate varying fastest. -/
def systems : Choices → List (List Nat)
  | [] => [[]]
  | b :: l => b.flatMap fun m => (systems l).map (m ++ ·)

def sizeOK (n : Nat) (m : List Nat) : Bool :=
  m.length == n && bounded (2*n) m

def check (n : Nat) (c : Choices) : Bool := (systems c).all (sizeOK n)

set_option maxHeartbeats 3000000 in
theorem named_rows :
    select gFamily [0,1,0,1,2] = CurveG.witness ∧
    select fFamily [0,1,0,2,2] = CurveF.witness ∧
    let m := select tripleFamily [0,1,0,2,2,0]
    m.length = 24 ∧ bounded 48 (m ++ m.map (timesOmega 24)) = true ∧
      rankFour 24 m = 48 := by decide +kernel

end TwistCompatibility.Genus2.Curves.Extension
