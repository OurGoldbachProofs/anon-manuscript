import PoissonMaster.MultiPacket.Logarithms
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 60000
namespace PoissonMaster.MultiPacket.Faces
open PoissonMaster.MultiPacket.Events PoissonMaster.MultiPacket.Logarithms

def low : List ℕ := [0,2,3,4,5]
def high : List ℕ := [2,3,4,5,6]
def corners : List ℕ → List (ℕ × ℚ × Vec)
  | [] => [(0,1,[1])]
  | j::js =>
    let a := low[j]!
    let b := high[j]!
    (corners js).flatMap fun (k,c,p) =>
      let w : ℚ := c*128/((b*b-a*a:ℕ):ℚ)
      [(a+k,w,prod [a/8,1] p),(b+k,-w,prod [b/8,1] p)]

def harm (n : ℕ) : ℚ := ((List.range n).map fun i => (1:ℚ)/(i+1:ℕ)).sum
def face (logs : List (ℚ × ℚ)) (js : List ℕ) (up : Bool) : ℚ :=
  ((corners js).map fun (k,c,p) =>
    if k ≥ 8 then 0 else
    let r : ℚ := 1-(k:ℚ)/8
    let e := logs[k]!
    let log := if decide (0 < c) == up then e.1 else e.2
    c*(p.zipIdx.map fun (u,t) =>
      let n := js.length+t-1
      u*r^n*(-log-harm n)/Nat.factorial n).sum).sum
def logs : List (ℚ × ℚ) :=
  (List.range 8).map fun k => (partialSum (arg k) 96, upper (arg k))
theorem boxes : (indices.zip ((av 0 0).zip (av 0 1))).all (fun (js,l,u) =>
    js.isEmpty || js == [5] ||
    decide (l < face logs js false ∧ face logs js true < u)) = true := by decide +kernel

def pairs (xs : List ℕ) : ℚ := (((List.range xs.length).map fun j =>
  if xs[j]! == 5 then (1:ℚ) else
    let i := xs[j]!
    let v : ℚ := (highs[i]!^2-lows[i]!^2)*factors[i]!^2/2
    v*((2*((xs.take j).count i)+1:ℕ):ℚ)).prod)

theorem rawPayment :
    indices.all (fun js => decide (pairs js ≤ 2) &&
      decide ((js.map fun j => ([2,3,4,5,6,8]:List ℕ)[j]!).sum ≤ 8)) = true := by
  decide +kernel
end PoissonMaster.MultiPacket.Faces
