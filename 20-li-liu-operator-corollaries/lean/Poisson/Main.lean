import Poisson.VariableEdge
import Poisson.Variation
import Poisson.SplitGain
import Poisson.Short
import Poisson.EvenGuard
import Poisson.CoupledGuard
import Poisson.Side
import Poisson.WallMixed
import Poisson.WallEven
import Poisson.WallDual
import Poisson.WallSigns
import Poisson.WallPrivate
import Poisson.WallShared
import Poisson.Transfer
import Poisson.StateResults

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace Poisson

theorem gains :
    0 < Mixed.margin ∧ 0 < Even.margin ∧ 0 < Coupled.margin :=
  ⟨Mixed.enough.2.2.2.2.2, Even.supports.2.2.2.2.2.2.2.2.2.2,
    Coupled.supports.2.2.2.2.2.2.2.2.2.2⟩

theorem exponents :
    (40000/96153:ℚ) < 1250000/3004777 ∧ (1250000/3004777:ℚ) < 208011/500000 ∧
    (208011/500000:ℚ) < 416052/10^6 ∧ 416052/10^6 < Mixed.barrier ∧
    Mixed.barrier < Mixed.critical ∧ Mixed.critical < Mixed.x ∧
    Mixed.x = 418873754816/10^12 ∧ Mixed.x < 418879683287/10^12 ∧
    (13976/10^4:ℚ) < 1000000/715507 ∧ (1000000/715507:ℚ) < 13979/10^4 ∧
    (13979/10^4:ℚ) < 139798/10^5 ∧ 139798/10^5 < Even.target ∧
    Even.target < Even.rigid ∧ Even.rigid < Even.x ∧
    Even.x = 14570453740/10^10 ∧ Even.x < 14570464155/10^10 ∧
    (13149/10^4:ℚ) < 100000/76051 ∧ (100000/76051:ℚ) < 328799/250000 ∧
    (328799/250000:ℚ) < 13152/10^4 ∧ 13152/10^4 < Coupled.target ∧
    Coupled.target < Coupled.rigid ∧ Coupled.rigid < Coupled.x ∧
    Coupled.x = 13509425620/10^10 ∧ Coupled.x < 13509427838/10^10 := by decide +kernel

def shortDet (q t d : ℚ) := (q-11013/5000+t*d)*(q-9*d/4)-d*(1-d)/4
theorem shortConstants :
    let L : ℚ := 220259999/10^8
    let t : ℚ := 191298163/10^8
    let q := 1+1/(2*Mixed.x)
    let q₀ : ℚ := 2193677078/10^9
    1/L < 103/158 ∧ t+(2/L+103/158)/12 < 188/100+(103/158)/4 ∧
    q₀ < q ∧ q < 21937/10^4 ∧ 495993/10^8 < (1/201:ℚ) ∧
    0 < shortDet q₀ t (495993/10^8) ∧ shortDet q t (495992/10^8) < 0 ∧
    shortDet q t (1/202) < 0 ∧ q < 11013/5000-t/216 := by decide +kernel

theorem shortInterval (d : ℝ) (hd : 495993/10^8 ≤ d) (hu : d ≤ 1/2) :
    let t : ℝ := 191298163/10^8
    let q : ℝ := 2193677078/10^9
    0 < q-11013/5000+t*d ∧ 0 < q-9*d/4 ∧
      d*(1-d)/4 < (q-11013/5000+t*d)*(q-9*d/4) := by
  dsimp
  refine ⟨by linarith, by linarith, ?_⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hu)]

#print axioms shortConstants
#print axioms shortInterval

theorem uniformBounds :
    (2:ℕ)^1700 * 128^160 < 2^3071 ∧ 3^14*10^61 < (32:ℕ)^45 ∧
    6*256^2*64*10^28*10^16 < (10:ℕ)^61 ∧
    (1/4:ℚ) < 5/18 ∧ (1/3:ℚ) < 3/8 ∧
    (1/4:ℚ) * (1/8) = 1/32 ∧ (1/8:ℚ)^4 / (24*6) = 1/589824 := by decide +kernel

#print axioms uniformBounds
#print axioms gains
#print axioms exponents
end Poisson
