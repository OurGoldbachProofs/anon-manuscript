import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace UniformLangHeight.TwistCoordinates

variable {F : Type*} [Field F]

def disc (a b : F) : F := -16 * (4 * a ^ 3 + 27 * b ^ 2)

def num (x a b : F) : F := x ^ 4 - 2 * a * x ^ 2 - 8 * b * x + a ^ 2

def den (x a b : F) : F := 4 * (x ^ 3 + a * x + b)

theorem scaleDisc (a b u : F) :
    disc (a * u ^ 4) (b * u ^ 6) = disc a b * u ^ 12 := by
  unfold disc
  ring

theorem slopeNumerator (x a b : F) :
    (3*x^2 + a)^2 - 2*x*den x a b = num x a b := by
  unfold num den
  ring

theorem zeroAbscissa (a b : F) (ha : a ≠ 0) : num 0 a b ≠ 0 := by
  simp [num, ha]

theorem scaledPoint (x y a b : F) (h : y^2 = x^3+a*x+b) (u : F) :
    (y*u^3)^2 = (x*u^2)^3 + (a*u^4)*(x*u^2) + b*u^6 := by
  rw [mul_pow, h]
  ring

theorem markedModel (x y a b : F) (hy : y ≠ 0) (h : y^2 = x^3+a*x+b) :
    let u := x / y
    let t := x*u^2
    t^2 = t^3 + (a*u^4)*t + b*u^6 := by
  have eq : y*(x/y)^3 = x*(x/y)^2 := by field_simp
  have p := scaledPoint x y a b h (x/y)
  rw [eq] at p
  exact p

theorem independentOfScale (x y a u : F) (hu : u ≠ 0) (hy : y ≠ 0) :
    a*u^4*((x*u^2)/(y*u^3))^4 = a*(x/y)^4 ∧
    a*u^6*((x*u^2)/(y*u^3))^6 = a*(x/y)^6 := by
  constructor <;> field_simp

theorem sixthQuotient (x d : F) :
    num x 0 d ^ 3 * (64*d*(x^3+d)^3) =
    d * den x 0 d ^ 3 * (x^3*(x^3-8*d)^3) := by
  unfold num den
  ring

theorem fourthQuotient (x d : F) :
    num x d 0 ^ 2 * (16*x^2*d*(x^2+d)^2) =
    d * den x d 0 ^ 2 * (x^2-d)^4 := by
  unfold num den
  ring

theorem modelAtTwo (x y c : F) (hc : c^3 = 4) :
    (2*y+1)^2 - (c*x)^3 - 1 = 4*(y^2+y-x^3) := by
  rw [mul_pow, hc]
  ring

theorem modelAtThree (x y z : F) (hz : z^2 = 3) :
    3*z*y^2 - (z*x-1)^3 - 1 = 3*z*(y^2-x^3+z*x^2-x) := by
  linear_combination (-z*x^3) * hz

end UniformLangHeight.TwistCoordinates

#print axioms UniformLangHeight.TwistCoordinates.scaleDisc
#print axioms UniformLangHeight.TwistCoordinates.slopeNumerator
#print axioms UniformLangHeight.TwistCoordinates.zeroAbscissa
#print axioms UniformLangHeight.TwistCoordinates.scaledPoint
#print axioms UniformLangHeight.TwistCoordinates.markedModel
#print axioms UniformLangHeight.TwistCoordinates.independentOfScale
#print axioms UniformLangHeight.TwistCoordinates.sixthQuotient
#print axioms UniformLangHeight.TwistCoordinates.fourthQuotient
#print axioms UniformLangHeight.TwistCoordinates.modelAtTwo
#print axioms UniformLangHeight.TwistCoordinates.modelAtThree
