import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace UniversalTwoTorsion.Certificate

def logUpper : ℚ :=
  ((List.range 8).map (fun j => (2 : ℚ) / ((2*j+1 : ℕ)*3^(2*j+1)))).sum +
  9/(4*17*3^17)

def tests (b u w : ℚ) : Prop :=
  let A := 8*(logUpper-1/2)
  let B := 4*(4*logUpper-1)/3
  let D := A+B+2*b*(353554/1000000)*A+3*b/4
  2*b-1+2*b*(353553/1000000)*u-D*u^2 > 2*b*w*(1+2*u)

theorem proportions :
    (353553/1000000 : ℚ)^2 < 1/8 ∧ (1/8 : ℚ) < (353554/1000000)^2 ∧
    tests (3/5) (241/100000) (166691/1000000) ∧
    tests (4/7) (1179/100000) (125603/1000000) := by
  unfold tests
  decide +kernel

theorem half :
    let u : ℚ := 51/100
    let w : ℚ := 44/3125
    let d := 197/2240*u - 612823/11354112*u^2 - w
    0 < d ∧ 4*u^2*w*(1-w)*(39277/2027520) < d^2 := by
  decide +kernel

#print axioms proportions
#print axioms half
end UniversalTwoTorsion.Certificate
