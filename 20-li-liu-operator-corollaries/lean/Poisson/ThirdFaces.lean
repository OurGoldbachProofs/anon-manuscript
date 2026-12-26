import Poisson.Logarithms
import Poisson.ThirdStateBasis
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 120000000
set_option maxRecDepth 60000
noncomputable section
namespace Poisson.Events.Third

open Poisson.Logarithms
def kernel (j e : ℕ) : Vec :=
  let f := profile j e
  ((prod [e/14,1] (prod f f)).zipIdx.map fun (x,i) => x*Nat.factorial i/var[j]!)
def corners : List ℕ → List (ℕ × ℚ × Vec)
  | [] => [(0,1,[1])]
  | j::js =>
    let a := low[j]!
    let b := high[j]!
    (corners js).flatMap fun (k,c,p) =>
      [(a+k,c,prod (kernel j a) p),(b+k,-c,prod (kernel j b) p)]
def harm (n : ℕ) : ℚ := ((List.range n).map fun i => (1:ℚ)/(i+1:ℕ)).sum
def harmonicTable := (List.range 25).map harm
def face (logs : List (ℚ × ℚ)) (js : List ℕ) (up : Bool) : ℚ :=
  ((corners js).map fun (k,c,p) =>
    if k ≥ 14 then 0 else
    let r : ℚ := 1-(k:ℚ)/14
    let e := logs[k]!
    (p.zipIdx.map fun (u,t) =>
      let n := js.length+t-1
      let log := if decide (0 < c*u) == up then e.1 else e.2
      c*u*r^n*(-log-harmonicTable[n]!)/Nat.factorial n).sum).sum
def exactLogs : List (ℚ × ℚ) :=
  (List.range 14).map fun k => (series (arg 14 k) 160, upper (arg 14 k))
def logs : List (ℚ × ℚ) := [(0/10^44,1/10^44), (7410797215372187846909742333603769290731691/10^44,7410797215372187846909742333603769290731692/10^44), (15415067982725830429287538506247745691409403/10^44,15415067982725830429287538506247745691409404/10^44), (24116205681688807046064128693622699789087801/10^44,24116205681688807046064128693622699789087802/10^44), (33647223662121293050459341021699209011148337/10^44,33647223662121293050459341021699209011148338/10^44), (44183275227903923173209439105630488841760374/10^44,44183275227903923173209439105630488841760375/10^44), (55961578793542268627088850052682659348608446/10^44,55961578793542268627088850052682659348608447/10^44), (69314718055994530941723212145817656807550013/10^44,69314718055994530941723212145817656807550014/10^44), (84729786038720361371010750652065402498959417/10^44,84729786038720361371010750652065402498959418/10^44), (102961941718115823992182553167516865818698350/10^44,102961941718115823992182553167516865818698351/10^44), (125276296849536799568812062198500316156158459/10^44,125276296849536799568812062198500316156158460/10^44), (154044504094714892312733962797883059306509430/10^44,154044504094714892312733962797883059306509431/10^44), (194591014905531330510535274344317972963708362/10^44,194591014905531330510535274344317972963744231/10^44), (263905732961525861452230871785391507607535796/10^44,263905732961525861461257933683182805334282047/10^44)]
theorem logCover :
    logs.length = 14 ∧ (logs.zip exactLogs).all
      (fun ((l,u),(a,b)) => decide (l ≤ a ∧ b ≤ u)) = true := by decide +kernel
#print axioms logCover

def region (n : ℕ) : Bool :=
  ((((indices.zip ((av 0 0).zip (av 0 1))).drop (n * 28)).take 28).all fun (js,l,u) =>
    js.isEmpty || js == [7] ||
    decide (l < face logs js false ∧ face logs js true < u))
theorem first : region 0 = true := by decide +kernel
#print axioms first

end Poisson.Events.Third
