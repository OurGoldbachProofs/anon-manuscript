import TwistCompatibility.Elliptic.Boundary.Profiles

namespace TwistCompatibility.Elliptic.Boundary

/-- Canonical nonzero triples use increasing order. -/
def triple (x y : Nat) : Codes := [x,y,x ^^^ y]

def planeOutputs (s : Codes) : Bool :=
  s.any (fun x => e x != 0) &&
  [0,1].all (fun a => [0,1].all fun b =>
    (s.all fun x => e x != 0 || f x a b != 0) &&
    s.any (fun x => f x a b != 0) && s.any (fun x => e x != f x a b))

def planeOK (x y : Nat) : Bool :=
  0 < x && x < y && y < (x ^^^ y) && !ox x y && planeOutputs (triple x y)

def row (x : Nat) : List Codes :=
  ((List.range 256).filter fun y => planeOK x y).map (triple x)

def planes : Profile := (List.range 256).flatMap row

def fullTests : List Profile :=
  (firstTests.map (fun t => t.map (fun s => s.erase 0))) ++ planes.map (fun s => [s])

def selectedCanonical : Profile :=
  [[9,38,47],[9,35,42],[9,21,28],[5,49,52],[11,128,139],[25,128,153],
   [30,33,63],[25,64,89],[11,64,75],[25,192,217],[11,192,203]]

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem plane_count : planes.length = 2176 := by decide +kernel

end TwistCompatibility.Elliptic.Boundary
