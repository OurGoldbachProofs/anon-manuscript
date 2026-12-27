import SerreConjectureIITrialityAndExceptional.SctPolarization

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000

namespace SerreConjectureIITrialityAndExceptional.Herm

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (S : SymCompAlgebra K V)


abbrev H (K V : Type) := (K × K × K) × V × V × V

def cubic (p q r a b c : K) (x y z : V) : K :=
  a*b*c - a*(q*r)*S.n x - b*(r*p)*S.n y - c*(p*q)*S.n z + S.b x (S.mul y z)

def norm (p q r : K) (X : H K V) : K :=
  cubic S p q r X.1.1 X.1.2.1 X.1.2.2 X.2.1 X.2.2.1 X.2.2.2

def off (p a : K) (x y z : V) : V := p • S.mul y z - a • x

def sharp (p q r : K) (X : H K V) : H K V :=
  let a := X.1.1
  let b := X.1.2.1
  let c := X.1.2.2
  let x := X.2.1
  let y := X.2.2.1
  let z := X.2.2.2
  ((b*c - q*r*S.n x,c*a - r*p*S.n y,a*b - p*q*S.n z),
    off S p a x y z,off S q b y z x,off S r c z x y)

def trace (p q r : K) (X Y : H K V) : K :=
  X.1.1 * Y.1.1 + X.1.2.1 * Y.1.2.1 + X.1.2.2 * Y.1.2.2 +
    q*r*S.b X.2.1 Y.2.1 + r*p*S.b X.2.2.1 Y.2.2.1 + p*q*S.b X.2.2.2 Y.2.2.2

theorem rotate (p q r a b c : K) (x y z : V) :
    cubic S q r p b c a y z x = cubic S p q r a b c x y z := by
  unfold cubic
  rw [← S.assoc, S.sym _ (S.mul y z)]
  ring

theorem weights (a b c : K) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    a/b * (b/c) * (c/a) = 1 := by field_simp

end SerreConjectureIITrialityAndExceptional.Herm
