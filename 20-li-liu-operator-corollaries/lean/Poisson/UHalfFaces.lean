import Poisson.Logarithms
import Poisson.UHalfStateBasis
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 120000000
set_option maxRecDepth 60000
noncomputable section
namespace Poisson.Events.UHalf

open Poisson.Logarithms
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
def harmonicTable := (List.range 25).map harm
def face (logs : List (ℚ × ℚ)) (js : List ℕ) (up : Bool) : ℚ :=
  ((corners js).map fun (k,c,p) =>
    if k ≥ 12 then 0 else
    let r : ℚ := 1-(k:ℚ)/12
    let e := logs[k]!
    (p.zipIdx.map fun (u,t) =>
      let n := js.length+t-1
      let log := if decide (0 < c*u) == up then e.1 else e.2
      c*u*r^n*(-log-harmonicTable[n]!)/Nat.factorial n).sum).sum
def exactLogs : List (ℚ × ℚ) :=
  (List.range 12).map fun k => (series (arg 12 k) 160, upper (arg 12 k))
def logs : List (ℚ × ℚ) := [(0/10^44,1/10^44), (8701137698962976616776590187374954097678397/10^44,8701137698962976616776590187374954097678398/10^44), (18232155679395462621171802515451463319738933/10^44,18232155679395462621171802515451463319738934/10^44), (28768207245178092743921900599382743150350971/10^44,28768207245178092743921900599382743150350972/10^44), (40546510810816438197801311546434913657199042/10^44,40546510810816438197801311546434913657199043/10^44), (53899650073268700512435673639569911116140609/10^44,53899650073268700512435673639569911116140610/10^44), (69314718055994530941723212145817656807550013/10^44,69314718055994530941723212145817656807550014/10^44), (87546873735389993562895014661269120127288947/10^44,87546873735389993562895014661269120127288948/10^44), (109861228866810969139524523692252570464749055/10^44,109861228866810969139524523692252570464749056/10^44), (138629436111989061883446424291635313615100026/10^44,138629436111989061883446424291635313615100027/10^44), (179175946922805500081247735838070227272299069/10^44,179175946922805500081247735838070227272299070/10^44), (248490664978800031022970936872245609285794590/10^44,248490664978800031022974558562531130173015251/10^44)]
theorem logCover :
    logs.length = 12 ∧ (logs.zip exactLogs).all
      (fun ((l,u),(a,b)) => decide (l ≤ a ∧ b ≤ u)) = true := by decide +kernel
#print axioms logCover

def region (n : ℕ) : Bool :=
  ((((indices.zip ((av 0 0).zip (av 0 1))).drop (n * 14)).take 14).all fun (js,l,u) =>
    js.isEmpty || js == [11] ||
    decide (l < face logs js false ∧ face logs js true < u))
theorem first : region 0 = true := by decide +kernel
#print axioms first

end Poisson.Events.UHalf
