import Poisson.AdvanceEven
import Poisson.EvenBudget
import Poisson.CoupledBudget

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 20000000
namespace Poisson.EvenWeights

def width (x : ℚ) := 2*x/(1+2*x)-1/10^11

/-- Lower endpoint for the margin, using integral bounds in units of 10⁻²⁰. -/
def margin (x g b l m : ℚ) :=
  (width x*(b+l^2/(2*m))-g)/10^20 - 1/10^17

/-- The opposite endpoints give a deficit for a whole class of profiles. -/
def deficit (x g b cap : ℚ) :=
  ((1+1/(2*x))*g-b-cap/2)/10^20 - 10/10^17

namespace Solo
def a : ℚ := 3136787/10^7
def x : ℚ := 364260879/250000000
def g : ℚ := 128563430558301044713
def b : ℚ := 172681254517999541070
def l : ℚ := 177988928950867
def m : ℚ := 177988930723080
def cap : ℚ := 267719914893757
def stop : ℚ := 1457041949718/10^12
def gain := margin x g b l m

theorem domain : EvenGram.rootBox 2116 4225 3136787 (10^7)
    5595326088288240633193680234943115423779093573450916955512460336 = true ∧
    0 < width x ∧ width x < 2*x/(1+2*x) ∧ (1+a)*width x < 2*(2*x-1)/(1+2*x) ∧
    g-1 < Even.G*10^20 ∧ Even.G*10^20 < g := by decide +kernel

theorem test : 0 < m ∧ 0 < l ∧ l^2/m < cap ∧
    190429301/10^16 < gain ∧ gain < 190429302/10^16 ∧
    x < Even.x ∧ 1457/1000 < stop ∧ stop < x ∧ 2-1/stop < 1+a ∧
    0 < deficit stop (g-1) (b+1) cap ∧
    127023741372/10^16 < deficit (1457/1000) (g-1) (b+1) cap := by decide +kernel

#print axioms domain
#print axioms test
end Solo

namespace Dual
def a : ℚ := 6494379/25000000
def x : ℚ := 3377352211/2500000000
def g : ℚ := 190403447539233567224
def b : ℚ := 260873951574169480676
def l : ℚ := 365690311215164
def m : ℚ := 365690314193637
def cap : ℚ := 573859664864758
def stop : ℚ := 1350938771457/10^12
def gain := margin x g b l m
def root : ℕ := 5926854029927743935883577440392437450169593785821364801955534549

theorem domain : EvenGram.rootBox 1444 3721 6494379 25000000 root = true ∧
    0 < width x ∧ width x < 2*x/(1+2*x) ∧ (1+a)*width x < 2*(2*x-1)/(1+2*x) ∧
    g-1 < (Coupled.G+EvenGram.realBox root*a*Coupled.gV)*10^20 ∧
    (Coupled.G+EvenGram.realBox (root+1)*a*Coupled.gV)*10^20 < g := by decide +kernel

theorem test : 0 < m ∧ 0 < l ∧ l^2/m < cap ∧
    447535572/10^16 < gain ∧ gain < 447535573/10^16 ∧
    x < Coupled.x ∧ 13509/10000 < stop ∧ stop < x ∧ 2-1/stop < 1+a ∧
    0 < deficit stop (g-1) (b+1) cap ∧
    202254446014/10^16 < deficit (13509/10000) (g-1) (b+1) cap := by decide +kernel

#print axioms domain
#print axioms test
end Dual

theorem both : 0 < Solo.gain ∧ 0 < Dual.gain ∧
    Even.x-Solo.x > 1/10^6 ∧ Coupled.x-Dual.x > 9/10^7 := by
  decide +kernel

#print axioms both
end Poisson.EvenWeights
