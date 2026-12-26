import Init
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
namespace NetHalves

-- Each slot has a guard bit and an offset. The two boundary slices are
-- collected before the next averaging step. The final comparison ignores
-- the lower bits of each slot.
def rep (n : Nat) := ((1 <<< (80*n)) - 1) / ((1 <<< 80) - 1)
def tint (n : Nat) := rep n <<< 78

def step (w mask p : Nat) := ((p + (p >>> w)) >>> 1) &&& mask

def gather (w mask lo hi : Nat) : Nat → Nat → Nat × Nat
  | 0,p => (p &&& lo,p &&& hi)
  | d+1,p =>
    let r := gather w mask lo (hi >>> w) d (step w mask p)
    ((p &&& lo) ||| (r.1 <<< w), (p &&& hi) ||| r.2)

def chop (n k t p : Nat) : Nat × Nat :=
  let mask := rep n * ((1 <<< 79)-1)
  let w := 80*t
  let slots := ((1 <<< (80*n)) - 1) / ((1 <<< (w*k))-1)
  let edge := slots * ((1 <<< w)-1)
  gather w mask edge (edge <<< (w*(k-1))) (k-1) p

def check (a b c : Nat) : Nat → Nat → Nat → Bool
  | 0,_,p => (p &&& tint (a*b*c)) == tint (a*b*c)
  | d+1,i,p =>
    let n := a*b*c
    let fl := tint n
    if p &&& fl == fl then true else
    let r := if i == 0 then chop n a (b*c) p else
      if i == 1 then chop n b c p else chop n c 1 p
    let j := if i == 2 || (i == 1 && c == 1) then 0 else i+1
    check a b c d j r.1 && check a b c d j r.2


def surface (u a b h : Nat) : Nat → Nat → Nat → Bool
  | 0,_,p =>
    let fl := (((1 <<< (u*a*b))-1)/((1 <<< u)-1)) <<< (u-2)
    (p &&& fl) == fl
  | d+1,i,p =>
    let copies := ((1 <<< (u*a*b))-1)/((1 <<< u)-1)
    let fl := copies <<< (u-2)
    if p &&& fl == fl then true else
    let y := b > 1 && (i ≥ 3 || h == 0)
    let w := if y then u else u*b
    let k := if y then b else a
    let mask := copies * ((1 <<< (u-1))-1)
    let edge := (((1 <<< (u*a*b))-1)/((1 <<< (w*k))-1))*((1 <<< w)-1)
    let r := gather w mask edge (edge <<< (w*(k-1))) (k-1) p
    let j := if y then 2 else i+1
    surface u a b h d j r.1 && surface u a b h d j r.2

def legal (u n p : Nat) :=
  let copies := ((1 <<< (u*n))-1)/((1 <<< u)-1)
  (p &&& (copies*((1 <<< (u-1))-1))) == p

theorem accept (a b c d i p : Nat) (h : p &&& tint (a*b*c) = tint (a*b*c)) :
    check a b c d i p = true := by
  cases d <;> simp [check,h]
end NetHalves

#print axioms NetHalves.accept
