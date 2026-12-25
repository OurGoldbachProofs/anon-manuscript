import Poisson.Kernel
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 40000000
set_option maxRecDepth 40000
namespace Poisson.Even

def tape : List Term :=
  block 0 0 0 [100000000, 345564776, 5127613180, -36054221731, 167208700099, -293044233761, 198477555240, -40518786175] ++
  block 1 0 0 [-210473541, 272340979, -6405066348, 18842451652, -11572137559] ++
  block 0 0 1 [-2864241, -22225835, -24480883, -490134379] ++
  block 2 0 0 [2469794704, -8604263323, 5577680724]

def x : ℚ := 145905/100000
def band := 2*x/(1+2*x)-1/1000000000
def h : ℚ := 131462/100000
def g : List ℚ := [100000,-281676,253477]
def rev : List ℚ := [100000-281676*h+253477*h^2,281676-2*253477*h,253477]
def margin := surplus (7/10) 1 band (prod g [h^2,-2*h,1])
    (0::0::0::0::prod (prod g rev) [1,-2,1]) tape

theorem exactSurplus : margin =
    (28779618745772503317804153872002137480466220857257288272127142764617053819829344910812186008057561804524265085339 : ℚ) /
    106738315585127726607970483321879815192867280283071833819998323761949092773437500000000000000 := by decide +kernel

theorem threshold : 0 < band ∧ band < 2*x/(1+2*x) ∧
    h*band < 2*(2*x-1)/(1+2*x) ∧ x < 1464/1000 ∧ 0 < margin := by
  simp only [exactSurplus]
  decide +kernel

#print axioms exactSurplus
#print axioms threshold
end Poisson.Even
