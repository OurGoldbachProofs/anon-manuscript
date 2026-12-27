import RotaLorentzianAndAbsorption.RlaPowers
import RotaLorentzianAndAbsorption.RlaWall

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace RotaLorentzianAndAbsorption

theorem rankTwoAllPowers (k : ℕ) (hk : 0 < k) :
    ¬ unitExchange (powerSupport parallelTwo k) := by
  apply allPowersFail parallelTwo validTwo hk (fun _ => false)
  unfold Good
  decide +kernel

theorem twoPointSection (s t : ℚ) :
    pairPoly (fun z => if z.1 = z.2 then s else t) = s^2+t^2 := by
  rw [pairExpansion]
  simp
  ring

theorem noMidpoint :
    pairPoly (fun _ => 2) ^ 2 <
    pairPoly (fun z => if z.1 = z.2 then 3 else 1) *
    pairPoly (fun z => if z.1 = z.2 then 1 else 3) := by
  rw [twoPointSection,twoPointSection,pairExpansion]
  norm_num

end RotaLorentzianAndAbsorption
