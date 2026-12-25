import Poisson.Wall
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 16000000
namespace Poisson.Separate

def n : ℕ := 3000
def h : ℕ := 3948
def T : ℕ := 1000*n
def H : ℕ := 1344*n
def U : ℕ := 10000000000
def up (a b : ℕ) := (a+b-1)/b

structure State where
  ok : Bool
  total : ℕ

def step (s : State) (i : ℕ) : State :=
  let y := h/2-i
  let x := y-1
  let r := n-x
  let t := n-y
  let u := n+y-h
  let z := n+x-h
  let a := if x < 600 then 37 else if x < 1320 then 43 else if x < 1680 then 26 else 0
  let k := 1350*n+a*t
  let f := 4*x*(h-y)
  let denom := f*k*H-r*u*T*T
  let num := (r*H+u*k)*h-2*t*z*T
  let q := if u = 0 then up (U*r*T) (n*k) else up (U*num*f*T) (n*h*denom)
  let c := s.total+q
  let good := decide ((u = 0 ∨ 0 < denom ∧ 0 < num) ∧
    10000*n^2*c+U*u^2*(3721*n-810*u) < U*t^2*(3469*n-10*a*y))
  ⟨s.ok && good,c⟩

theorem evenGrid :
    ((List.range 1974).foldl step ⟨true,0⟩).ok = true ∧
    (3/4 : ℚ)^2 < 192*(31/10000)*(27/20-3/8) ∧
    1/(2*(1344/1000:ℚ)) ≤ 3721/10000 ∧
    81/1000 ≤ 1/(6*(1344/1000:ℚ)*(1344/1000+171/1000)) ∧
    (312/10000:ℚ)^2 < 4*(6/1000)*(81/1000) ∧
    (732/1000:ℚ)^2+2*(732/1000) < 2 ∧
    (2:ℚ)*13/27 < (732/1000)*(329/250) ∧
    (2:ℚ)*(10/7)/(1+2*(10/7)) = 20/27 := by decide +kernel

def trialBand : ℚ := trial (5/2) (372281323269/10^12)
def check (d x : ℚ) : Bool :=
  let u := x/10^12
  let l := (x-1)/10^12
  let b := 2*l/(1+d*l)
  decide (0 < b ∧ b^2+5*b < 2 ∧ trialBand < 2*u/(1+d*u))

theorem symplectic :
    check 1 228713553879 = true ∧ check 2 296535165409 = true ∧
    check 3 421535165409 = true ∧ check 4 728713553879 = true ∧
    check 5 2686140661635 = true ∧
    (1/3:ℚ)^2+5*(1/3) < 2 := by decide +kernel

theorem odd :
    let x : ℚ := 1093070330818/10^12
    let y := x-1/10^12
    let b := (2*y-1)/(1+2*y)
    0 < b ∧ b^2+5*b < 2 ∧ trialBand < (2*x-1)/(1+2*x) ∧ x < 10931/10000 := by
  decide +kernel

#print axioms evenGrid
#print axioms symplectic
#print axioms odd
end Poisson.Separate
