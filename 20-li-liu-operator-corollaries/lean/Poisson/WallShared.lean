import Poisson.Gaussian
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 40000
namespace Poisson.WallShared

def shape : Gaussian.Row := [1,76/100,-71/100,42/100]
def h : ℚ := 1285613/10^6
def fee : ℚ := (13087453365763-40881080398-373961063760+719387058039)/10^15

def test (x : ℚ) : Bool :=
  let B := 2*x/(1+2*x)
  let b := B-1/10^10
  let p : ℚ := 16/25
  let g := Gaussian.G p shape 0 []
  let u := Gaussian.U p (4/5) 1 shape 0 []
  decide (0 < b ∧ (2-1/x)*B < h*b ∧ B < (1+1/10^6)*b ∧
    b*(u-fee)-g < -(17/10^6:ℚ))

theorem common (x y u v b B : ℝ) (hx : B < b*(x+u))
    (hy : B < b*(y+v)) : 2*B < b*(x+y+u+v) := by linarith

theorem budget :
    (51/50:ℚ)*(13087516855/10^12) < fee ∧
    (6999/5000:ℚ) < 1399801/10^6 ∧
    (8/300:ℚ)*(9/8) = 9/300 ∧
    test (6999/5000) = true ∧ test (1399801/10^6) = true := by decide +kernel

#print axioms common
#print axioms budget
end Poisson.WallShared
