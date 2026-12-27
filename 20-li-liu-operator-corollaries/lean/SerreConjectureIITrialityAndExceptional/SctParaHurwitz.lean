import SerreConjectureIITrialityAndExceptional.SctParaFlex
import SerreConjectureIITrialityAndExceptional.SctParaTrace
import SerreConjectureIITrialityAndExceptional.SctParaBilinear
import SerreConjectureIITrialityAndExceptional.SctPfisterPolar

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreConjectureIITrialityAndExceptional.Oct

variable {K : Type} [Field K]
variable (a b c : K)

theorem regular (h : (2 : K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (x : O K) (hx : ∀ y, polar a b c x y = 0) : x = 0 := by
  funext i
  fin_cases i
  · simpa [polar, ha, hb, hc, h] using hx ![1, 0, 0, 0, 0, 0, 0, 0]
  · simpa [polar, ha, hb, hc, h] using hx ![0, 1, 0, 0, 0, 0, 0, 0]
  · simpa [polar, ha, hb, hc, h] using hx ![0, 0, 1, 0, 0, 0, 0, 0]
  · simpa [polar, ha, hb, hc, h] using hx ![0, 0, 0, 1, 0, 0, 0, 0]
  · simpa [polar, ha, hb, hc, h] using hx ![0, 0, 0, 0, 1, 0, 0, 0]
  · simpa [polar, ha, hb, hc, h] using hx ![0, 0, 0, 0, 0, 1, 0, 0]
  · simpa [polar, ha, hb, hc, h] using hx ![0, 0, 0, 0, 0, 0, 1, 0]
  · simpa [polar, ha, hb, hc, h] using hx ![0, 0, 0, 0, 0, 0, 0, 1]

theorem composition (h : (2 : K) ≠ 0) (x y : O K) :
    norm a b c (para a b c x y) = norm a b c x * norm a b c y :=
  composition_of_flex _ _ _ h (diagonal a b c) (scale a b c) (cyclic a b c) (left a b c) x y

theorem pfister_mul (h : (2 : K) ≠ 0) (x y : O K) :
    norm a b c (product a b c x y) = norm a b c x * norm a b c y := by
  simpa [para_eq, bar_bar, bar_norm] using composition a b c h (bar x) (bar y)

def paraHurwitz (h : (2 : K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    SymCompAlgebra K (O K) where
  mul := para a b c
  n := norm a b c
  b := polar a b c
  addL := addL a b c
  addR := addR a b c
  smulL := smulL a b c
  smulR := smulR a b c
  polar := expand a b c
  quad := quad a b c
  scale := scale a b c
  linear := linear a b c
  regular := regular a b c h ha hb hc
  assoc := assoc a b c
  left := left a b c
  right := right a b c
  comp := composition a b c h

end SerreConjectureIITrialityAndExceptional.Oct
