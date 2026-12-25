import Poisson.Kernel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000
namespace Poisson

def soTape : List Term :=
  block 0 0 [1000000,1051647,-5185806,5315814,-8424482,11927827,-4059007,-1668205] ++
  block 1 0 [-813704,9573686,-4359905,-17010678,12754789] ++
  block 0 1 [-8369,-12052,-104547,10752] ++
  block 2 0 [-13543752,28259699,-14812720] ++
  block 1 1 [-4038,13873] ++ block 0 2 [-7077,-46669]

def evenTape : List Term :=
  block 0 0 [1000000,2506448,-4333583,27759172,-40052873,19101484] ++
  block 1 0 [-1428335,384446,3301155] ++ block 0 1 [-37834,-359357] ++
  block 2 0 [-1100915]

def evenMargin : ℚ :=
  surplus (7/10) 1 (3727/5000) [329^2,-2*329*250,250^2]
    [0,0,0,0,250^4,-2*250^4,250^4] evenTape

def soBand : ℚ := 83790298162097/183790300000000
def soMargin : ℚ :=
  surplus (427/1000) 2 soBand [50,-35,72]
    [0,0,50*87,-35*87-50*109,72*87+35*109+50*72,-72*109-35*72,72*72] soTape

theorem evenTestExact : evenMargin =
    (313417659968848923658393594752874685227873487269579451893084160 : ℚ) /
      447425996642841598194926834702645185707165981 := by decide +kernel

#print axioms evenTestExact

theorem evenTest :
    let x : ℚ := 183/125
    let b : ℚ := 3727/5000
    0 < b ∧ b < 2*x/(1+2*x) ∧ b*(329/250) < 2*(2*x-1)/(1+2*x) ∧
    x < 2 ∧ 0 < evenMargin := by
  simp only [evenTestExact]
  decide +kernel

#print axioms evenTest

theorem mixedTestExact : soMargin =
    (3582393113035754885989184979872484105682496025094788925331971157651560435141923337321211310305900041837025212350404526620009320863515309877660398024488852 : ℚ) /
      3301705922349074048827228780197634021803859316314769556057578974045346331742775089044737638787710052374104329052543605983155315090375121589114619 := by decide +kernel

#print axioms mixedTestExact

theorem mixedTest :
    let x : ℚ := 837903/2000000
    0 < soBand ∧ soBand < 2*x/(1+2*x) ∧ x < 41895436/100000000 ∧
      0 < soMargin := by
  simp only [mixedTestExact]
  decide +kernel

#print axioms mixedTest
end Poisson
