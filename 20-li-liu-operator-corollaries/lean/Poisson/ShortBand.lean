import Poisson.Short
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 40000
namespace Poisson.Short
open Poisson.Packet
def dropRoot : ℕ := 56684150027366938252161870
def gain : ℚ := 12222678495156077985662220458051437688478505270992118168985874649145047687761645520869666237838217772092115717326959143773602417047512811503245295033319231397053715517336779385463/21303139475317610666677603544976309283413854548255804857102819236249600000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def pen := shift 4 (prod (prod Poisson.Even.g (flip Poisson.Even.g)) [1,-2,1])
def mult := prod Poisson.Even.g [h^2,-2*h,1]
def drop := ((prod pen gram).zipIdx.map fun (u,i) => u*(h-1)^i/(p+i)).sum*10^16
theorem freeEnd : drop = gain ∧ root 31395 dropRoot 100000 = true ∧
    325/10^5*10^26 < gain*(dropRoot:ℚ)/10^26 := by decide +kernel
def x : ℚ := 145763/100000
def b : ℚ := 2*x/(1+2*x)-1/10^9
def base := surplus (7/10) 1 b mult pen Poisson.Even.tape
def exactBase : ℚ := -85487241387963209602270765506885745554084622693918826010117971166684054585307024895155456004834560847050790686057/718557960520094721105794858409424615713299143630851930037344759581412675000000000000000000
theorem uncorrected : base = exactBase := by decide +kernel
theorem shortPositive : 0 < b ∧ b < 2*x/(1+2*x) ∧
    h*b < 2*(2*x-1)/(1+2*x) ∧ exactBase < 0 ∧
    0 < exactBase+b/2*gain*(dropRoot:ℚ)/10^26 := by decide +kernel
#print axioms freeEnd
#print axioms uncorrected
#print axioms shortPositive
end Poisson.Short
