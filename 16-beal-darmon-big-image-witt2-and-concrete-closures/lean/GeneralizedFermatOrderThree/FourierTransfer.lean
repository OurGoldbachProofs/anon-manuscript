import GeneralizedFermatOrderThree.HexagonFibres
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GeneralizedFermatOrderThree

variable {K : Type*} [Field K]

theorem twistedFactors (x y z : K) (hz : z^2+z+1=0) :
    (x+y) + (z*x+z^2*y) + (z^2*x+z*y) = 0 ∧
    (x+y)*(z*x+z^2*y)*(z^2*x+z*y) = x^3+y^3 ∧
    z*(x+y)-(z*x+z^2*y) = (z-z^2)*y := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (x+y)*hz
  · linear_combination ((z-1)*(x^3+y^3) + z^2*(x^2*y+x*y^2))*hz
  · ring

theorem rootFlex (u a b : K) (ha : a ≠ 0)
    (h : u^3*b = a) : (u^3)⁻¹*a = b := by
  have hzero : u^3 ≠ 0 := by
    intro ht
    rw [ht,zero_mul] at h
    exact ha h.symm
  rw [← h,inv_mul_cancel_left₀ hzero]

theorem threeOrderShare (m : ℚ) (a b c : ℚ) (ha : a=1/2) (hb : b=1/2)
    (hs : a+b+c=m) : c-1/2=m-3/2 := by linarith

theorem goodPlaceSum :
    (10729/100000 + 1/6 + 2*(3/8) : ℚ) = 307187/300000 ∧
    (2*(10729/100000)+1/12-1162675/10000000+2*(1/4) : ℚ) < 307187/300000 ∧
    (3*(10729/100000-10009/100000)+2*(1/8) : ℚ) < 307187/300000 := by
  decide +kernel

/-- E is an ordered scalar field of logarithms. The inputs are three
separate X rows, the product formula and a local loss budget. -/
theorem normSumSlope {E : Type*} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
    (H U h t a b c l₁ l₂ l₃ R : E)
    (x₁ : 10729/100000*a < h/12+l₁)
    (x₂ : 10729/100000*b < h/12+l₂)
    (x₃ : 10729/100000*c < h/12+l₃)
    (prod : a+b+c=U)
    (arch : h ≤ H/3+t)
    (cost : l₁+l₂+l₃+t/4 ≤ 3068/100*t + 307187/300000*R)
    (large : H ≤ U) (ht : 0 < t) :
    H < 1281*t + 307187/7187*R := by
  linarith

theorem noncancellationSlope {E : Type*} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
    (H U t R : E) (h : 10729/100000*U < H/12+3068/100*t+307187/300000*R)
    (large : 4*H ≤ 5*U) :
    3748/5*H < 9204000*t + 307187*R := by
  linarith

#print axioms twistedFactors
#print axioms rootFlex
#print axioms threeOrderShare
#print axioms goodPlaceSum
#print axioms normSumSlope
#print axioms noncancellationSlope

end GeneralizedFermatOrderThree
