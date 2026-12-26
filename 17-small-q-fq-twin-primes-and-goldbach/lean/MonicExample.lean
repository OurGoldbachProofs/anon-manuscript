import Std

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

namespace MonicExample
open Std Lean.Grind

/-- Coefficients in ascending order. -/
def digit (x i : Nat) : Nat := x / 3^i % 3

def add (n a b : Nat) : Nat :=
  match n with
  | 0 => 0
  | k+1 => (a%3+b%3)%3 + 3*add k (a/3) (b/3)

def neg (n a : Nat) : Nat := add n a a

def step (k a b : Nat) : Nat :=
  let sh := 3*a
  match digit sh k with
  | 0 => sh
  | 1 => add (k+1) sh (neg (k+1) b)
  | _ => add (k+1) sh b

def residue (k n x b : Nat) : Nat :=
  match n with
  | 0 => 0
  | m+1 => add k (digit x 0) (step k (residue k m (x/3) b) b)

def noDivisor (h d k : Nat) : Bool :=
  (List.range (3^k)).all fun a => residue k (d+1) h (3^k+a) != 0

theorem smallDivisors :
    noDivisor 748 6 1 && noDivisor 748 6 2 && noDivisor 748 6 3 &&
    noDivisor 14 2 1 := by decide +kernel

theorem evaluations : (List.range 3).map (fun a => residue 1 7 748 (3+a)) =
    [1,1,1] ∧ residue 2 7 748 14=8 := by decide +kernel

theorem fourth_power {A : Type} [CommRing A] (t : A)
    (f : t*t+t+2=0) (ch : (3:A)=0) :
    (2+2*t)^4= -1 := by
  have h : (2+2*t)^2=t-1 := by
    have := congrArg (fun z => z*t) ch
    grind
  have e : (t-1)^2= -1 := by
    have := congrArg (fun z => z*t) ch
    grind
  have r : (2+2*t)^4=((2+2*t)^2)^2 := by grind
  rw [r,h,e]

end MonicExample
