import Mathlib.Data.Nat.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ConwayThrackleFigureEightSystems

def crossingSign (i j : Nat) : Int :=
  if (i == 0 || i == 5) && (j == 0 || j == 5) then 0
  else if (i+j+(if (i == 2 || i == 3) && (j == 0 || j == 1) then 1 else 0)) % 2 == 0
    then 1 else -1

def signedTotal (p : Nat → Int) : Int := ((List.range 6).map p).sum

def withinSix (i : Nat) : List Nat :=
  match i with
  | 0 => [4,2,3]
  | 1 => [3,5,4]
  | 2 => [0,4,5]
  | 3 => [5,1,0]
  | 4 => [2,0,1]
  | _ => [1,3,2]

def crossSix (i : Nat) (b : Bool) : List Nat :=
  if i == 0 || i == 5 then
    if b then [1,2,3,4] else [2,1,4,3]
  else
    if b then [1,0,3,2,5,4] else [0,1,2,3,4,5]

def visits (i : Nat) : List Nat :=
  if i < 6 then withinSix i ++ (crossSix i false).map (· + 6)
  else (withinSix (i-6)).map (· + 6) ++ crossSix (i-6) true

def location (i j : Nat) : Nat :=
  ((List.range i).map (fun k => (visits k).length)).sum + (visits i).idxOf j

def vertexAt (i : Nat) : Nat := if i % 6 == 0 then 0 else i
def endAt (i : Nat) : Nat := vertexAt (i + 1)

def meet (i j : Nat) : Bool :=
  vertexAt i != vertexAt j && vertexAt i != endAt j &&
  endAt i != vertexAt j && endAt i != endAt j

def checkOrder (i : Nat) : Bool :=
  decide (visits i).Nodup &&
    (visits i).all (· < 12) &&
    (List.range 12).all (fun j =>
      (visits i).contains j == meet i j &&
      (!meet i j || location i j % 2 != location j i % 2))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1500000 in
theorem spoof_certificate :
    (List.range 6).all (fun i => signedTotal (crossingSign i) == 0 &&
      signedTotal (fun j => crossingSign j i) == 0) = true ∧
    (List.range 12).all checkOrder = true ∧
    ((List.range 12).map (fun k => (visits k).length)).sum = 100 ∧
    -crossingSign 2 0 = 1 ∧ crossingSign 2 5 = -1 := by
  repeat' apply And.intro
  all_goals decide +kernel

def scoreBits (x y : Int) (b : Bool) : List Bool :=
  let p := decide (0 < x) || decide (0 < y)
  let n := decide (x < 0) || decide (y < 0)
  let pp := decide (0 < x) && decide (0 < y)
  let nn := decide (x < 0) && decide (y < 0)
  let ge := !n || p
  let gt := p && !n
  [!nn || !b, if b then ge else !nn, if b then gt else ge, if b then pp else gt, !b && pp]

theorem score_correct (x y : Int) (b : Bool) (hx : -1 ≤ x ∧ x ≤ 1) (hy : -1 ≤ y ∧ y ≤ 1) :
    scoreBits x y b =
    ([-2,-1,0,1,2] : List Int).map (fun t => decide (t ≤ x + y - if b then 1 else 0)) := by
  have a : x = -1 ∨ x = 0 ∨ x = 1 := by omega
  have c : y = -1 ∨ y = 0 ∨ y = 1 := by omega
  rcases a with a | a | a <;> rcases c with c | c | c <;> subst x <;> subst y <;>
    cases b <;> decide

end ConwayThrackleFigureEightSystems
