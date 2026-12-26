import Poisson.AdvanceBands
import Poisson.AdvanceStates
import Poisson.MixedOverlap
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
import Poisson.StateBlend
import Poisson.Transfer
import Poisson.StateResults
import Poisson.StateSupplement
import Poisson.AdvanceMix
import Poisson.AdvanceEvenBounds
import Poisson.AdvanceWall
import Poisson.AdvancePrice

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace Poisson

theorem gains :
    0 < Mixed.margin ∧ 0 < Even.margin ∧ 0 < Coupled.margin :=
  ⟨Mixed.enough.2.2.2.2.2, Even.supports.2.2.2.2.2.2.2.2.2.2,
    Coupled.supports.2.2.2.2.2.2.2.2.2.2⟩

theorem exponents :
    (40000/96153:ℚ) < 5000000/12019077 ∧ (5000000/12019077:ℚ) < 2080069/5000000 ∧
    (2080069/5000000:ℚ) < 416052/10^6 ∧ 416052/10^6 < Mixed.barrier ∧
    Mixed.barrier < Mixed.critical ∧ Mixed.critical < Mixed.x ∧
    Mixed.x = 418869218152/10^12 ∧ Mixed.x < 418870000000/10^12 ∧
    (13976/10^4:ℚ) < 156250/111797 ∧ (156250/111797:ℚ) < 698899/500000 ∧
    (698899/500000:ℚ) < 139798/10^5 ∧ 139798/10^5 < Even.target ∧
    Even.target < Even.rigid ∧ Even.rigid < Even.x ∧
    Even.x = 14570446624/10^10 ∧ Even.x < 14570453740/10^10 ∧
    (13149/10^4:ℚ) < 100000/76043 ∧ (100000/76043:ℚ) < 164399/125000 ∧
    (164399/125000:ℚ) < 13152/10^4 ∧ 13152/10^4 < Coupled.target ∧
    Coupled.target < Coupled.rigid ∧ Coupled.rigid < Coupled.x ∧
    Coupled.x = 13509417970/10^10 ∧ Coupled.x < 13509425620/10^10 := by decide +kernel

def shortDet (q t d : ℚ) := (q-11013/5000+t*d)*(q-9*d/4)-d*(1-d)/4
theorem shortConstants :
    let L : ℚ := 220259999/10^8
    let t : ℚ := 191298163/10^8
    let q := 1+1/(2*Mixed.x)
    let q₀ : ℚ := 2193690007124/10^12
    1/L < 103/158 ∧ t+(2/L+103/158)/12 < 188/100+(103/158)/4 ∧
    q₀ < q ∧ q < 21937/10^4 ∧ 495274/10^8 < (1/201:ℚ) ∧
    0 < shortDet q₀ t (495274/10^8) ∧ shortDet q t (495273/10^8) < 0 ∧
    shortDet q t (1/202) < 0 ∧ q < 11013/5000-t/216 := by decide +kernel

theorem shortInterval (d : ℝ) (hd : 495274/10^8 ≤ d) (hu : d ≤ 1/2) :
    let t : ℝ := 191298163/10^8
    let q : ℝ := 2193690007124/10^12
    0 < q-11013/5000+t*d ∧ 0 < q-9*d/4 ∧
      d*(1-d)/4 < (q-11013/5000+t*d)*(q-9*d/4) := by
  dsimp
  refine ⟨by linarith, by linarith, ?_⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hu)]

#print axioms shortConstants
#print axioms shortInterval

theorem uniformBounds :
    (2:ℕ)^1700 * 128^160 < 2^3071 ∧ 3^14*10^61 < (32:ℕ)^45 ∧
    6*256^2*64*10^34*10^16 < (10:ℕ)^61 ∧
    (1/4:ℚ) < 5/18 ∧ (1/3:ℚ) < 3/8 ∧
    (1/4:ℚ) * (1/8) = 1/32 ∧ (1/8:ℚ)^4 / (24*6) = 1/589824 := by decide +kernel

theorem reflectionGaps :
    0 < (2080069/5000000:ℚ)-5000000/12019077 ∧
    (2080069/5000000:ℚ)-5000000/12019077 < 1/10^5 ∧
    0 < (698899/500000:ℚ)-156250/111797 ∧ (698899/500000:ℚ)-156250/111797 < 2/10^4 ∧
    0 < (164399/125000:ℚ)-100000/76043 ∧ (164399/125000:ℚ)-100000/76043 < 2/10^4 := by
  decide +kernel

#print axioms reflectionGaps
#print axioms uniformBounds
#print axioms gains
#print axioms exponents

theorem improvedGains :
    0 < Mixed.Marked.surplus Mixed.Marked.point ∧
    0 < EvenWeights.Solo.gain ∧ 0 < EvenWeights.Dual.gain := by
  exact ⟨Mixed.Marked.bounds.2.2.2.2.2.2.2.2.2.2.1,
    EvenWeights.both.1, EvenWeights.both.2.1⟩

theorem improvedThresholds :
    (832019/2000000:ℚ) < 41601/10^5 ∧
    (1397779/10^6:ℚ) - 25000/17887 < 12/10^5 ∧
    (82199/62500:ℚ) - 2500000/1901011 < 1/10^4 ∧
    Mixed.Marked.point < 418865/10^6 ∧
    Mixed.Marked.point < Mixed.x ∧
    EvenWeights.Solo.x < Even.x ∧ EvenWeights.Dual.x < Coupled.x := by
  decide +kernel

#print axioms improvedGains
#print axioms improvedThresholds
end Poisson
