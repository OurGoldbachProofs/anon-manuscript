import FixedResidueHughes.EdgeTransform

namespace FixedResidueHughes

/-- The nonzero increment separates the two square roots even over the
algebraic closure. This is the vertical-fibre elimination polynomial. -/
theorem verticalPolynomial {K : Type} [Field K] (t u a b d e : K)
    (hu : u^2 = t^2 + e) (hd : a*u+b*t=d*t*u) :
    (a-d*t)^2*(t^2+e)-b^2*t^2=0 := by
  rw [← hu]
  have he : (a-d*t)*u = -b*t := by linear_combination hd
  rw [← mul_pow, he]
  ring

theorem verticalConstant {K : Type} [Field K] (a b d e : K)
    (ha : a ≠ 0) (he : e ≠ 0) :
    (a-d*0)^2*((0:K)^2+e)-b^2*0^2 ≠ 0 := by
  simpa using mul_ne_zero (pow_ne_zero 2 ha) he

theorem translatedRadical {K : Type} [Field K] (u v t a b : K)
    (eq : u^2=t^2+a) (ev : v^2=t^2+b) (hab : a ≠ b) :
    (u-v)*(u+v) ≠ 0 := by
  intro h
  apply hab
  linear_combination h - eq + ev

/-- After cancelling both inherited signs the third corner is still nonzero. -/
theorem isolatedCorner {K : Type} [Field K] (x y z a b : K)
    (h : x^2 = a) (k : y^2 = b) (l : z^2 = a+b)
    (ha : a ≠ 0) (hb : b ≠ 0) (h₂ : (2:K) ≠ 0) :
    x+y+z ≠ 0 := fun e => poleNonzero x y z a b e h k l ha hb h₂

theorem affinePairing {K : Type} [Field K] (d u v a b : K)
    (h : u*d = a*v+b) :
    u*d-a*v = b := by linear_combination h

/-- Orthogonal summation on the last digit transposes abscissa and slope. -/
theorem slopeDigits (p x y s t m : ℤ) :
    (x+p*y)*(m+p*t)+p*y*s =
    x*m+p*x*t+p*y*(m+s)+p^2*y*t := by ring

theorem differenceDigits (p x y s t a b : ℤ) :
    (a+p*(x+y)*s)-(b+p*x*t) = a-b+p*y*s+p*x*(s-t) := by ring

theorem oneCollision (p x y d : ℤ) (h : p ∣ x-d) (k : p ∣ y-d) :
    p ∣ x-y := by simpa using dvd_sub h k

theorem complementaryCosts (s g f u V H T : ℚ)
    (hg : 0 ≤ g) (hf : 0 ≤ f)
    (hj : 8*s+V < 4*(T+H)) (hz : 8*s+2*u < 4*(T+H))
    :
    8*(s-g-f)+V+8*g+2*f < 4*(T+H) ∧
    8*(s-g-f)+2*u+4*g+2*f < 4*(T+H) ∧
    8*(s-g-f)+u+V/2+6*g+2*f < 4*(T+H) := by
  refine ⟨?_,?_,?_⟩ <;> linarith

end FixedResidueHughes
