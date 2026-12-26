import Std

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

namespace AffineShiftedStrip.CartierDeletion.TangentPencil

/-- Restriction of the six trilinear slices to the four columns in the text.
    Vectors are written with the first coordinate in the units place. -/
def slice (x y : Nat) : List Nat :=
  let a := x%3
  let b := x/3%3
  let c := x/9%3
  let d := x/27
  let e := y%3
  let f := y/3%3
  let g := y/9%3
  let h := y/27
  let i := a*e
  let j := a*f+b*e
  let k := a*g+c*e
  let l := a*h+d*e
  let m := b*f
  let n := b*g+c*f
  let o := b*h+d*f
  let p := c*g
  let r := c*h+d*g
  let s := d*h
  [(i+2*l+2*n+2*o+2*r+s)%3,
   (i+2*k+l+n+o+2*p+r)%3,
   (2*i+2*j+m+2*n+o+2*r)%3,
   (i+2*j+2*k+m+n+2*p+r+2*s)%3,
   (2*l+2*o+2*s)%3,
   (2*i+j+2*k+2*o+r+s)%3]

def entries (xs : List Nat) : List (List Nat) :=
  match xs with
  | [] => []
  | x::ys => ((x::ys).map (slice x)) ++ entries ys

def pivot (rows : List (List Nat)) : Option (List Nat) :=
  rows.find? (fun r => r.headD 0 != 0)

/-- A nonzero pivot is its own inverse in the field. -/
def clearHead (p r : List Nat) : List Nat :=
  let z := (2*p.headD 0*r.headD 0)%3
  if z == 0 then r.tail else
    r.tail.zipWith (fun a b => (a+z*b)%3) p.tail

def rank : Nat → List (List Nat) → Nat
  | 0, _ => 0
  | n+1, rs =>
    match pivot rs with
    | none => rank n (rs.map List.tail)
    | some p => 1+rank n (rs.map (clearHead p))

def test (xs : List Nat) : Bool := xs.length ≤ rank 6 (entries xs)

def check : Nat → (Nat → List Nat) → Bool
  | 0, _ => true
  | n+1, f => test (f n) && check n f

theorem lines :
    check 27 (fun t => [1+3*t]) &&
    check 9 (fun t => [3+9*t]) &&
    check 3 (fun t => [9+27*t]) && test [27] = true := by decide +kernel

theorem planes_first :
    check 81 (fun t => [1+9*(t%9),3+9*(t/9)]) = true := by decide +kernel

theorem planes_rest :
    check 27 (fun t => [1+3*(t%3)+27*(t/3%3),9+27*(t/9)]) &&
    check 9 (fun t => [1+3*t,27]) &&
    check 9 (fun t => [3+27*(t%3),9+27*(t/3)]) &&
    check 3 (fun t => [3+9*t,27]) && test [9,27] = true := by decide +kernel

theorem hyperplanes :
    check 27 (fun t => [1+27*(t%3),3+27*(t/3%3),9+27*(t/9)]) &&
    check 9 (fun t => [1+9*(t%3),3+9*(t/3),27]) &&
    check 3 (fun t => [1+3*t,9,27]) && test [3,9,27] = true := by decide +kernel

theorem ambient : rank 6 (entries [1,3,9,27]) = 6 := by decide +kernel

/-- The unrestricted estimate with no dimensional allowance cannot
    hold: the first and the sum of the next three with signs have zero image. -/
def restrictedNull (t u d e a c : Int) : List Int :=
  [0,-d-e,-e-u,-d+e-u,-a,c,
   -d-e,d+e,-d+e-t+u,d-t+u,-a,c,
   -e-u,-d+e-t+u,-e-u,-d+e-t+u,0,-c,
   -d+e-u,d-t+u,-d+e-t+u,d+t,a,c,
   -a,-a,0,a,e-t-u,0,
   c,c,-c,c,0,-d+e+t+u]

theorem isotropic_plane (t u d e a c : Int) :
    let m := restrictedNull t u d e a c
    m[0]! = 0 ∧ (m[1]!+m[2]!-m[3]!)%3=0 ∧
    (m[7]!+m[14]!+m[21]! + 2*(m[8]!-m[9]!-m[15]!))%3=0 := by
  simp [restrictedNull]
  omega

end AffineShiftedStrip.CartierDeletion.TangentPencil
