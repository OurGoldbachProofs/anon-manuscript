import Std
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

namespace AffineShiftedStrip.ThreeStep.Energy
/-- Evaluation at 2^14. With digits 0,1,2 the sum of the nonnegative
coefficients is at most (49+2*36)^2+2*49 < 2^14. -/
def ternary (i : Nat) :=
  ((i%3) <<< 14) + ((i/3%3) <<< 28) + ((i/9) <<< 42)

def digit (v : Nat) (i : Nat) := (v >>> (14*i)) % 16384 % 3
def key (v : Nat) := digit v 1 + 3*(digit v 2 + 3*(digit v 3 +
  3*(digit v 4 + 3*(digit v 5 + 3*digit v 6))))
def index (a c x y : Nat) :=
  let X := 1 + ternary x
  let Y := 1 + ternary y
  let A := ternary a
  let C := ternary c
  key ((X*X+2*A*A)*(Y*Y+2*C*C)+2*X*Y)

/-- Two histograms, the second reversed. Every bin is at most 729 and
every coefficient after convolution is at most 729 squared. -/
def point (i : Nat) := (1 <<< (20*i)) + (1 <<< (20*(1457-i)))

def histogram (a c : Nat) :=
  ((List.range 27).map fun x =>
    ((List.range 27).map fun y => point (index a c x y)).sum).sum

def foldThree (v n : Nat) :=
  let b := 1 <<< (20*n)
  v%b + (v >>> (20*n))%b + (v >>> (40*n))
def collision (x y n : Nat) := ((x*y) >>> (20*(n-1))) % 1048576

/-- Pack the seven collision counts in base 2^30, enough even after
summation over the 729 half-difference pairs. -/
def collect (x y : Nat) : Nat → Nat
  | 0 => x*y
  | j+1 =>
    let n := 3^j
    (collision x y (3*n) <<< (30*(j+1))) + collect (foldThree x n) (foldThree y n) j

def counts (a c : Nat) :=
  let v := histogram a c
  collect (v % (1 <<< 14580)) (v >>> 14580) 6

def row (a : Nat) := ((List.range 27).map fun c => counts a c).sum
def allCounts := ((List.range 27).map row).sum

def totalAt (j : Nat) := (allCounts >>> (30*j)) % (1 <<< 30)
def cumulative (j : Nat) : Rat := (3^j : Rat) * (totalAt j : Rat) / 27^6
def primitive : Nat → Rat
  | 0 => cumulative 0
  | j+1 => cumulative (j+1) - cumulative j
end AffineShiftedStrip.ThreeStep.Energy
