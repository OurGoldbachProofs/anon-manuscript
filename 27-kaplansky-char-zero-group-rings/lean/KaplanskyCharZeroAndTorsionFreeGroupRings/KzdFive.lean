import KaplanskyCharZeroAndTorsionFreeGroupRings.KzdWindow

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem fiveBase : evalFive (zSum supportG 1 * zSum inverseG 1) = 14 := by
  rw [fiveLeft]
  decide +kernel

theorem fiveLeftEven (w : P → ℤ) :
    2 ∣ evalFive (zSum supportG w * zSum inverseG 1) := by
  rw [fiveLeft]
  exact sumEvenFive supportG (rowFive inverseG) w (by decide +kernel)

theorem fiveRightEven (w : P → ℤ) :
    2 ∣ evalFive (zSum supportG 1 * zSum inverseG w) := by
  rw [fiveRight]
  exact sumEvenFive inverseG (colFive supportG) w (by decide +kernel)

theorem fiveExpand (u v x y : IntegralP) :
    (u+2*x)*(v+2*y) = u*v + 2*(x*v) + 2*(u*y) + 4*(x*y) := by noncomm_ring

theorem gardamNoFour (w t : P → ℤ) (z : IntegralP) :
    (zSum supportG 1 + 2*zSum supportG w)*(zSum inverseG 1 + 2*zSum inverseG t) ≠
    1 + 4*z := by
  intro h
  have eq := congrArg evalFive h
  have e : evalFive 1 = 0 := by rw [MonoidAlgebra.one_def, fiveSingle]; decide
  rw [fiveExpand, fiveAdd, fiveAdd, fiveAdd, fiveBase, fiveTwo, fiveTwo, fiveFour,
    fiveAdd, e, fiveFour] at eq
  have h₁ := fiveLeftEven w
  have h₂ := fiveRightEven t
  omega

theorem gardamNoEight (w t : P → ℤ) (z : IntegralP) :
    (zSum supportG 1 + 2*zSum supportG w)*(zSum inverseG 1 + 2*zSum inverseG t) ≠
    1 + 8*z := by
  rw [show (8:IntegralP) = 4*2 by norm_num, mul_assoc]
  exact gardamNoFour w t (2*z)

end KaplanskyCharZeroAndTorsionFreeGroupRings
