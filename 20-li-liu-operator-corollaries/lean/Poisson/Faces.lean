import Poisson.Logarithms
import Poisson.StateBasis
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 120000000
set_option maxRecDepth 60000
namespace Poisson.Faces
open Poisson.Events Poisson.Logarithms

def kernel (j e : ℕ) : Vec :=
  let f := profile j e
  ((prod [e/12,1] (prod f f)).zipIdx.map fun (x,i) => x*Nat.factorial i/var[j]!)
def corners : List ℕ → List (ℕ × ℚ × Vec)
  | [] => [(0,1,[1])]
  | j::js =>
    let a := low[j]!
    let b := high[j]!
    (corners js).flatMap fun (k,c,p) =>
      [(a+k,c,prod (kernel j a) p),(b+k,-c,prod (kernel j b) p)]
def harm (n : ℕ) : ℚ := ((List.range n).map fun i => (1:ℚ)/(i+1:ℕ)).sum
def face (logs : List (ℚ × ℚ)) (js : List ℕ) (up : Bool) : ℚ :=
  ((corners js).map fun (k,c,p) =>
    if k ≥ 12 then 0 else
    let r : ℚ := 1-(k:ℚ)/12
    let e := logs[k]!
    (p.zipIdx.map fun (u,t) =>
      let n := js.length+t-1
      let log := if decide (0 < c*u) == up then e.1 else e.2
      c*u*r^n*(-log-harm n)/Nat.factorial n).sum).sum
def logs : List (ℚ × ℚ) :=
  (List.range 12).map fun k => (series (arg k) 160, upper (arg k))
def region (n : ℕ) : Bool :=
  ((((indices.zip ((av 0 0).zip (av 0 1))).drop (n * 37)).take 37).all fun (js,l,u) =>
    js.isEmpty || js == [11] ||
    decide (l < face logs js false ∧ face logs js true < u))
theorem first : region 0 = true := by decide +kernel
#print axioms first
end Poisson.Faces
