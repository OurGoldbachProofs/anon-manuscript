import OddPrimeSelmerLifting.Curves
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddPrimeSelmerLifting.GenusZero

namespace Fricke
variable {K : Type} [Field K] [CharZero K]

def j₃ (t : K) := (t+27)*(t+3)^3/t
def j₅ (t : K) := (t^2+10*t+5)^3/t
def j₇ (t : K) := (t^2+13*t+49)*(t^2+5*t+1)^3/t
def j₁₃ (t : K) := (t^2+5*t+13)*(t^4+7*t^3+20*t^2+19*t+1)^3/t

omit [CharZero K] in
theorem involution {a t : K} (ha : a ≠ 0) (ht : t ≠ 0) : a/(a/t) = t := by
  field_simp

theorem three {t : K} (h : t ≠ 0) :
    j₃ (729/t) = (t+27)*(t+243)^3/t^3 := by
  unfold j₃
  field_simp
  ring

theorem five {t : K} (h : t ≠ 0) :
    j₅ (125/t) = (t^2+250*t+3125)^3/t^5 := by
  unfold j₅
  field_simp
  ring

theorem seven {t : K} (h : t ≠ 0) :
    j₇ (49/t) = (t^2+13*t+49)*(t^2+245*t+2401)^3/t^7 := by
  unfold j₇
  field_simp
  ring

theorem thirteen {t : K} (h : t ≠ 0) :
    j₁₃ (13/t) =
      (t^2+5*t+13)*(t^4+247*t^3+3380*t^2+15379*t+28561)^3/t^13 := by
  unfold j₁₃
  have a : (13/t)^2+5*(13/t)+13 = 13*(t^2+5*t+13)/t^2 := by field_simp; ring
  have b : (13/t)^4+7*(13/t)^3+20*(13/t)^2+19*(13/t)+1 =
      (t^4+247*t^3+3380*t^2+15379*t+28561)/t^4 := by field_simp; ring
  rw [a,b]
  field_simp

end Fricke

end OddPrimeSelmerLifting.GenusZero
