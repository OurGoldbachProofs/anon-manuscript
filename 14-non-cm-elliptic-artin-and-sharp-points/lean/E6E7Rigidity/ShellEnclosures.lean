import RootArithmetic
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 36000000
set_option maxRecDepth 30000

namespace ShellEnclosures
open RootArithmetic

def primary : List (Nat × Nat) := [(2,72),(4,270),(6,720),(8,936),(10,2160),
  (12,2214),(14,3600),(16,4590),(18,6552),(20,5184),(22,10800),(24,9360),
  (26,12240),(28,13500),(30,17712),(32,14760),(34,25920),(36,19710)]
def secondary : List (Nat × Nat) := [(4,54),(6,72),(10,432),(12,270),(16,918),
  (18,720),(22,2160),(24,936),(28,2700),(30,2160),(34,5184),(36,2214),(40,5616),
  (42,3600),(46,9504),(48,4590),(52,9180),(54,6552),(58,15120),(60,5184),
  (64,14742),(66,10800),(70,21600),(72,9360)]

-- Twice a translate by the fundamental weight. Only even slots contribute.
def cosets :=
  2*(coord false 3 4)^5 * ([49,16,1,4,25,64].map (base^·)).sum +
  (coord true 3 4)^5 * ([34,10,4,16,46].map (base^·)).sum

def dual (i : Nat) := (if i % 3 == 0 then cell false (i/3) else 0) + (cosets/base^i)%base

theorem spectra :
    primary = ((List.range 18).map fun i => (2*(i+1),cell false (2*(i+1)))) ∧
    secondary = (((List.range 36).map fun i => (2*(i+1),dual (2*(i+1)))).filter
      fun z => z.2 != 0) := by decide +kernel

def scale := 10^42
def root := 1200936955176002726675465387349542846298407
def circle := 3141592653589793238462643383279502884197169
def radix := 10^38
def unit := 10^33

theorem rootBound : root^6 < 3*scale^6 ∧ 3*scale^6 < (root+1)^6 := by decide +kernel

def divide (hi : Bool) (p q : Nat) :=
  if hi then (p+q-1)/q else p/q

def horner (x : Nat) (hi : Bool) : Nat → Nat
  | 0 => if hi then 2*scale else scale
  | i+1 => scale + divide hi (x*horner x hi i) (radix*256*(40-i))

def squareStep (hi : Bool) (y : Nat) : Nat → Nat
  | 0 => y
  | n+1 => divide hi ((squareStep hi y n)^2) scale

def exponential (x : Nat) (hi : Bool) := squareStep hi (horner x hi 40) 8

-- Reverse continuant for the normalized weights, using common x denominator radix.
def frac (x a : Nat) : Nat → Nat × Nat
  | 0 => (0,1)
  | n+1 =>
    let f := frac x a n
    let j := 80-n
    (radix*f.2,(x+(2*j+a-1)*radix)*f.2-j*(j+a)*radix*f.1)

def kernel (x : Nat) (side high : Bool) : Nat × Nat :=
  if side then
    if high then
      let f := frac x 2 80
      ((f.2-2*f.1)*radix,x*f.2)
    else frac x 1 80
  else (radix*(x^3+3*radix*x^2+6*radix^2*x+6*radix^3),x^4)

def point (i : Nat) (rev high : Bool) :=
  let p := if high then circle+1 else circle
  if rev then divide high (i*p*(if high then root+1 else root)*radix) (3*scale^2)
  else divide high (i*p*radix) (if high then root else root+1)

def shellTerm (rev side high : Bool) (z : Nat × Nat) :=
  let x := point z.1 rev (!high)
  let k := kernel x side high
  let e := exponential x (!high)
  divide high (unit*z.2*scale*k.1) (k.2*e)

def band (rev side high : Bool) :=
  ((if rev then secondary else primary).map (shellTerm rev side high)).sum

def energy (rev high : Bool) :=
  let val := 3*unit/4 + band rev false high + band (!rev) true high + (if high then 1 else 0)
  divide high (val*(if high then circle+1 else circle)^4) (6*scale^4*10^7)

theorem lower : energy false false = 1529357004979633934337076822 := by decide +kernel
theorem upper : energy false true = 1529357004979633934337076823 := by decide +kernel
theorem dualLower : energy true false = 1534733990344804230868806783 := by decide +kernel
theorem dualUpper : energy true true = 1534733990344804230868806784 := by decide +kernel
end ShellEnclosures

#print axioms ShellEnclosures.spectra
#print axioms ShellEnclosures.rootBound
#print axioms ShellEnclosures.lower
#print axioms ShellEnclosures.upper
#print axioms ShellEnclosures.dualLower
#print axioms ShellEnclosures.dualUpper
