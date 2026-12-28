

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CernySynchronizingAndSpectralDescentSystems

def unitBox : Nat := 31457280000

def topDiv (x y : Nat) := (x + y - 1) / y

def gainBox (C h : Nat) : Nat :=
  36 * (unitBox - C) * ((unitBox / 4 - h)^2 - (unitBox / 6 - h)^2)

def stepBox (b z : Nat) : Nat :=
  let t := 2*b + 2*z - unitBox
  let p := min (2*z) (min b (t/2))
  b - p*(t-p) / b

def iterateBox (C r l L k a g base rhs : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | fuel+1, i, b, h =>
    let z := l - (i+3)*k
    let H := if b < 2*a then min h (L+i*k+g) else h
    if b < a then true
    else if 3*k*(b-a)*unitBox^2 < 4*r*z^3 then true
    else if rhs < base + gainBox C H then true
    else if z = 0 then false
    else iterateBox C r l L k a g base rhs fuel (i+1) (stepBox b z) H

def cutBox (c C r R l L : Nat) : Bool :=
  let k := topDiv (C*C) (2*unitBox)
  let a := (unitBox+r)/3
  let g := topDiv (2*C*C*unitBox+(unitBox^2-c^2)*(unitBox-2*a)) (2*unitBox^2)
  let base := 4*c*(unitBox+c)*unitBox + c*(2*unitBox-5*C)^2
  let cap := unitBox-R + topDiv ((5*unitBox+R)*C*C) (unitBox^2)
  let rhs := 4*(unitBox-c)*R*min (6*L) cap + 19*(unitBox/1250)*unitBox^2
  if 2*k+g < l then true
  else iterateBox C r l L k a g base rhs 9 0 unitBox (2*L+g)

def coverBox : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _, _, _ => false
  | fuel+1, c, C, r, R, l, L =>
    if cutBox c C r R l L then true
    else if max (R-r) (4*(L-l)) ≤ 3*(C-c) then
      let d := (c+C)/2
      coverBox fuel c d r R l L && coverBox fuel d C r R l L
    else if 4*(L-l) ≤ R-r then
      let d := (r+R)/2
      coverBox fuel c C r d l L && coverBox fuel c C d R l L
    else
      let d := (l+L)/2
      coverBox fuel c C r R l d && coverBox fuel c C r R d L

def compactCertificate : Bool :=
  coverBox 34 (21*unitBox/10000) (204*unitBox/1000) 0 (unitBox/2) 0 (unitBox/4)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem compact_verified : compactCertificate = true := by decide +kernel

end CernySynchronizingAndSpectralDescentSystems
