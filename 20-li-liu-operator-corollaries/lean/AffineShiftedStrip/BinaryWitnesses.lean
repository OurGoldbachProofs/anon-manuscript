import Init

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

namespace AffineShiftedStrip.Binary

/-- Low bit first. At each step the coefficient of T^d is reduced using h. -/
def product (Q h : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | i+1, x, y =>
    let t := if 2*x < Q then 2*x else (2*x) ^^^ h
    (if y % 2 == 0 then 0 else x) ^^^ product Q h i t (y / 2)

def mul (d h : Nat) := product (2^d) h d

def residues (d : Nat) := List.range (2^d)
def nonzero (d : Nat) := (residues d).drop 1
def inverse (d h x : Nat) := ((nonzero d).find? fun y => mul d h x y == 1).getD 0
def units (d h : Nat) := (nonzero d).filter fun x => inverse d h x != 0
def primes (d : Nat) := (residues d).map (2^d + ·) |>.filter fun h =>
  (nonzero d).all fun x => inverse d h x != 0

def firstPrime (d h : Nat) :=
  ((List.range d).flatMap fun i => if i == 0 then [] else primes i).find?
    fun x => inverse d h x != 0

theorem trivialUnits : units 2 6 = [1] ∧ firstPrime 2 6 = none := by decide +kernel

theorem cubicSlopes :
    ((residues 3).map fun i => firstPrime 3 (8+i)) =
    [some 3,some 2,some 7,some 2,some 7,some 2,some 3,some 2] := by decide +kernel

theorem quarticSlopes :
    ((residues 4).map fun i => firstPrime 4 (16+i)) =
    [some 3,some 2,some 11,some 2,some 7,some 2,some 3,some 2,
      some 7,some 2,some 3,some 2,some 3,some 2,some 7,some 2] := by decide +kernel

/-- In degree one both prime weights are one. The translation is T ↔ T+1. -/
def pairs (u : Nat → Bool) :=
  ([2,3].flatMap fun x => [2,3].map fun y => (x,y)).filter fun xy =>
    u xy.1 && u xy.2 && xy.2 == (xy.1 ^^^ 1)

theorem equalitySlice (u : Nat → Bool) (hT : u 2 = true) (hS : u 3 = true) :
    pairs u = [(2,3),(3,2)] ∧ (pairs u).length = 2 := by
  simp [pairs,hT,hS]

/-- Count negative signs in the sum for the character reading the highest bit. -/
def sumKl (d h a b : Nat) : Int :=
  let neg := (units d h).countP fun x =>
    2^(d-1) ≤ (mul d h a x ^^^ mul d h b (inverse d h x))
  ((units d h).length : Int) - 2*neg

/-- Primitive pairs in a field, after scaling the first nonzero parameter to one. -/
def maximum (d h : Nat) :=
  ((residues d).map fun b => (sumKl d h 1 b).natAbs).foldl Nat.max 0

theorem fieldTwo : primes 1 = [2,3] ∧ (primes 1).map (maximum 1) = [1,1] := by
  decide +kernel
theorem fieldFour : primes 2 = [7] ∧ (primes 2).map (maximum 2) = [3] := by
  decide +kernel
theorem fieldEight : primes 3 = [11,13] ∧ (primes 3).map (maximum 3) = [5,5] := by
  decide +kernel
theorem fieldSixteen : primes 4 = [19,25,31] ∧
    (primes 4).map (maximum 4) = [7,7,7] := by decide +kernel
theorem fieldThirtyTwo : primes 5 = [37,41,47,55,59,61] ∧
    (primes 5).map (maximum 5) = [11,11,11,11,11,11] := by decide +kernel

theorem sixthPower : sumKl 6 64 1 1 = 16 := by decide +kernel

end AffineShiftedStrip.Binary
