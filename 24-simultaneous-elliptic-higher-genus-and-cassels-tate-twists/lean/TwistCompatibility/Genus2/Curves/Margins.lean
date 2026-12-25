import TwistCompatibility.Genus2.Curves.CurveH
import TwistCompatibility.Genus2.Curves.Checks

namespace TwistCompatibility.Genus2.Curves.CurveH

/-- Ordered by −1,2,3,5,11,61, and the unit of the total leading coefficient.
The last bit is present exactly off the diagonal. -/
def masks : List (List Nat) :=
  [[0,79,65,99,67], [78,0,65,67,99], [64,64,0,65,65], [98,66,64,0,79]]

def representative (x : Nat) : Int :=
  [(-1 : Int),2,3,5,11,61].zipIdx.foldl
    (fun a z => if x.testBit z.2 then a*z.1 else a) 1

def checkRoot (i j : Nat) : Bool :=
  let x := ((masks[i]?.getD [])[j]?.getD 0)
  let a := (model.roots[i]?.getD 0) - (model.roots[j]?.getD 0)
  if i == j then x == 0 && a == 0
  else x.testBit 6 && x < 128 && a != 0 &&
    [1,2,11].any (fun (z : Int) => a == representative x * z^2)

theorem factorization :
    ((List.range 4).all fun i => (List.range 5).all (checkRoot i)) = true := by
  decide +kernel

def freshRows (z : Nat) : List Nat :=
  masks.map fun row =>
    let ys := row.map fun x => if x == 0 then 0 else 2 + parity (x &&& z)
    pack (row.zipWith (fun x y => if x == 0 then sumBits ys else y) ys)

inductive Place where
  | real (i : Fin 2)
  | dyadic (i : Fin 4)
  | three (i : Fin 2)
  | five (i : Fin 4)
  | eleven (i : Fin 4)
  | sixtyOne (i : Fin 4)
  | fresh (i : Fin 128)

def Place.h : Place → Nat
  | .real _ => 2
  | .dyadic _ => 6
  | _ => 4

def Place.e : Place → Nat
  | .dyadic _ => 1
  | .three _ => 1
  | .five i => if i.val == 1 then 2 else 0
  | _ => 0

def Place.L : Place → List Nat
  | .real i => localRows charts 0 i.val
  | .dyadic i => localRows charts 2 i.val
  | .three i => localRows charts 3 i.val
  | .five i => localRows charts 5 i.val
  | .eleven i => localRows charts 11 i.val
  | .sixtyOne i => localRows charts 61 i.val
  | .fresh i => freshRows i.val

def Place.B (v : Place) : List Nat :=
  (List.range (v.h/2)).flatMap fun j => [3 <<< (4*j), 8 <<< (4*j)]

def Place.checked (v : Place) : Bool :=
  bounded (2*v.h) (v.B ++ v.L) && rank v.B == v.h && rank v.L == v.h &&
  rank (v.B ++ v.L) + v.e == v.h + v.h / 2

theorem checked (v : Place) : v.checked = true := by
  cases v <;> rename_i i <;> revert i <;> decide +kernel

def torsion (p i : Nat) : List Nat :=
  let d := ((charts.filter fun l => l.p == p).map Chart.d)[i]?.getD 0
  (model.roots.take 4).map fun x => pack (classes model p d ⟨x,1,0,0,1,0⟩)

def projectionOK (L : List Nat) : Bool :=
  let q := L.map (· >>> 4)
  L.length == 4 && bounded 4 q && rank q == 4

theorem ramified :
    (∀ i : Fin 128, projectionOK (freshRows i.val) = true) ∧
    (∀ p ∈ [5,11,61], ∀ z : Fin 2, projectionOK (torsion p (2+z.val)) = true) := by
  decide +kernel

end TwistCompatibility.Genus2.Curves.CurveH
