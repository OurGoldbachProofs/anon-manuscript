import TwistCompatibility.Genus2.Curves.Margins

namespace TwistCompatibility.Genus2.Curves.CurveH

def character (i : Fin 2) : Int := if i.val == 0 then 1 else -1

def radix (a b c d e f g : Fin 2) : Nat :=
  a.val + 2*b.val + 4*c.val + 8*d.val + 16*e.val + 32*f.val + 64*g.val

def weight (x : Nat) (l : List Int) : Int :=
  (l.zipIdx.map fun z => if x.testBit z.2 then z.1 else 1).prod

def rootSign (a b c d e f g : Fin 2) (x : Nat) : Int :=
  weight x [character a,character b,character c,character d,character e,character f] * character g

def cells : List Nat := [64,65,66,67,78,79,98,99]

theorem weights : (cells.all fun x =>
    representative x == weight x [-1,2,3,5,11,61]) = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem unit_signs (a b c d e f g : Fin 2) :
    (cells.all fun x =>
      parity (x &&& radix a b c d e f g) ==
        if rootSign a b c d e f g x == 1 then 0 else 1) = true := by
  revert a b c d e f g
  decide +kernel

def rootDiff (i j : Nat) : Int :=
  (model.roots[i]?.getD 0) - (model.roots[j]?.getD 0)

def maskAt (i j : Nat) : Nat := (masks[i]?.getD [])[j]?.getD 0

theorem factored (i : Fin 4) (j : Fin 5) :
    let x := maskAt i.val j.val
    let a := rootDiff i.val j.val
    (i.val = j.val ∧ x = 0 ∧ a = 0) ∨ (x ∈ cells ∧ x ≠ 0 ∧ a ≠ 0 ∧
      ∃ z ∈ ([1,2,11] : List Int), a = representative x * z^2) := by
  revert i j
  decide +kernel

def rootRow (i : Fin 4) (c : Fin 4 → Fin 5 → Nat) : Nat :=
  let ys := List.ofFn (c i)
  pack (List.ofFn fun j : Fin 5 => if i.val == j.val then sumBits ys else c i j)

def freshCell (z : Nat) (i : Fin 4) (j : Fin 5) : Nat :=
  let x := maskAt i.val j.val
  if x == 0 then 0 else 2 + parity (x &&& z)

theorem fresh_encoding (z : Fin 128) :
    freshRows z.val = List.ofFn fun i => rootRow i (freshCell z.val) := by
  rfl

end TwistCompatibility.Genus2.Curves.CurveH
