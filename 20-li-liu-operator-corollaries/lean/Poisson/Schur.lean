import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
namespace Poisson.Schur

def m : ℕ := 2048
def scale : ℕ := 10000*m^3
def unit : ℕ := 1000000000
def posPart (i : ℕ) : ℕ := 260*m*i+2740*i*i
def negPart : ℕ := 400*m*m
def lowM (j : ℕ) : ℕ :=
  let a := posPart (j+1)
  let v := if negPart ≤ a then m-j else m-j-1
  21975*m^3+v*negPart-v*a

def lowD (j : ℕ) : ℕ :=
  let a := posPart j
  let v := if negPart ≤ a then j else j+1
  1967*m^3+v*a-v*negPart

def nr (n : ℕ) : ℕ → ℕ
  | 0 => unit
  | a+1 => let t := nr n a; (t+n/t)/2

def roundUp (a b : ℕ) : ℕ := (a+b-1)/b

structure Acc where
  ok : Bool
  rest : ℕ
  tail : ℕ

def step (v : Acc) (j : ℕ) : Acc :=
  let k := lowM j
  let l := lowM (m-j-1)
  let r := m-j
  let n := j*r*unit^2/(m*m)
  let z := if j = 0 then 0 else nr n 12
  let p := roundUp (4*scale*(unit*(r*l+(j+1)*k)-z*scale*m)) (m*(4*k*l-scale^2))
  let t := v.tail + roundUp (unit*(j+1)*2*r*scale) (m*(2*r*l+j*scale))
  let res := decide (100*scale < 47*k ∧ 100*scale < 47*l ∧ z*z ≤ n ∧ p ≤ v.rest ∧
    (v.rest+t)*m*scale < lowD j * unit * (r-1)^2)
  let hi := if 4*j < m then decide (47*scale < 200*lowD (m-j-1))
    else decide (t*m*scale < lowD (m-j-1)*unit*j^2)
  ⟨v.ok && res && hi, v.rest-p, t⟩

def result : Acc := (List.range 1024).foldl step ⟨true,402334268299,0⟩

theorem grid : result.ok = true ∧ result.rest = 0 ∧
    (47/100 : ℚ)^2 < 192*(8/10000)*(9/5-47/200) ∧
    (1:ℚ)/(2*(879/400-1)) = 200/479 ∧ (416/1000:ℚ) < 200/479 := by
  decide +kernel

#print axioms grid
end Poisson.Schur
