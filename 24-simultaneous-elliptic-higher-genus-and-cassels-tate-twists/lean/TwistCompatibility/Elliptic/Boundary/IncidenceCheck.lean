import TwistCompatibility.Elliptic.Boundary.Incidence

namespace TwistCompatibility.Elliptic.Boundary
abbrev Col := Nat × Nat

def atLeast (j : Nat) (L : List Col) : Nat :=
  match L with
  | [] => if j = 0 then 2^2295-1 else 0
  | p::ps => if j = 0 then 2^2295-1 else
      atLeast j ps ||| (p.2 &&& atLeast (j-1) ps)

def sorted (L : List Col) : Nat :=
  match L with
  | [] => 0
  | p::ps =>
    let x := p.2
    let y := x >>> 1
    let h := sorted ps
    let d := x ^^^ y
    (d &&& y) ||| (h ^^^ (h &&& d))

def ox (x y : Nat) : Bool := (x.testBit 0 && y.testBit 3) ^^ (x.testBit 3 && y.testBit 0) ^^
  ((x.testBit 0 ^^ x.testBit 1) && y.testBit 5) ^^ ((x.testBit 3 ^^ x.testBit 4) && y.testBit 2) ^^
  (x.testBit 5 && (y.testBit 0 ^^ y.testBit 1)) ^^ (x.testBit 2 && (y.testBit 3 ^^ y.testBit 4)) ^^
  (x.testBit 6 && y.testBit 7) ^^ (x.testBit 7 && y.testBit 6)

def iso (L : List Col) : Bool :=
  match L with
  | [] => true
  | p::ps => ps.all (fun q => ((p.2 &&& q.2) == 0) || !ox p.1 q.1) && iso ps

set_option maxRecDepth 4000
set_option maxHeartbeats 1200000
theorem sorted_all : sorted table.reverse = 2^2294-1 := by decide +kernel
theorem coords_all : table.map Prod.fst = List.range 256 := by decide +kernel
theorem enough : atLeast 16 table = 2^2295-1 := by decide +kernel
theorem incidenceOrthogonal : iso table = true := by decide +kernel

end TwistCompatibility.Elliptic.Boundary
