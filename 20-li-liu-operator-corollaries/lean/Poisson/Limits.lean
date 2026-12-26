import Poisson.Reflection
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace Poisson.Limits

theorem mixed (x G F : ℝ) (hx : 0 ≤ x) (hg : 0 < G)
    (h : F ≤ (220192/100000)*G) (win : G < (2*x/(1+2*x))*F) : 3125/7512 < x := by
  have a := Reflection.necessity (220192/100000) x G F (by norm_num) hx hg h win
  norm_num at a ⊢
  exact a

theorem oneSide (x G F : ℝ) (hx : 0 ≤ x) (hg : 0 < G)
    (h : F ≤ (1357795/1000000)*G) (win : G < (2*x/(1+2*x))*F) : 100000/71559 < x := by
  have a := Reflection.necessity (1357795/1000000) x G F (by norm_num) hx hg h win
  norm_num at a ⊢
  exact a

theorem bothSides (x G F : ℝ) (hx : 0 ≤ x) (hg : 0 < G)
    (h : F ≤ (138031/100000)*G) (win : G < (2*x/(1+2*x))*F) : 50000/38031 < x := by
  have a := Reflection.necessity (138031/100000) x G F (by norm_num) hx hg h win
  norm_num at a ⊢
  exact a

theorem determinant (H A L z e d : ℝ) :
    4*(A-L+e*(1-(H-d)))*(A-z*d)-(H-d)*d =
      (1-4*e*z)*d^2+(4*(A*e-z*(A-L+e*(1-H)))-H)*d+4*A*(A-L+e*(1-H)) := by ring

/-- The two noise sources have second moments A, B and covariance C. -/
theorem reflectionLaw (A B C c s w : ℝ) (ha : A=1) (hb : B=1) (hc : C=0)
    (hw : w^2=1) (ht : c^2+s^2=1) :
    (c*w)^2*A+2*c*w*s*C+s^2*B=1 ∧ c*w*A+s*C=c*w := by
  subst A
  subst B
  subst C
  constructor
  · linear_combination c^2*hw + ht
  · ring

theorem constantGain (r k L m s C D : ℝ)
    (h : C ≤ (L-k-D)*r^2+(L-m)*s*r) (hr : s+r=1) :
    k*r^2+C+D*r^2+m*s*r ≤ L*r := by
  nlinarith only [h, congrArg (fun u => L*r*u) hr]

theorem majorize {ι : Type} [Fintype ι] (f a : ι → ℝ) (d u : ℝ)
    (hd : 0 < d) (h : 1 ≤ d*u) :
    (∑ i, a i*f i)^2/d ≤ u*(∑ i, a i*f i)^2 := by
  rw [div_le_iff₀ hd]
  nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (∑ i, a i*f i))]

#print axioms mixed
#print axioms oneSide
#print axioms bothSides
#print axioms determinant
#print axioms reflectionLaw
#print axioms constantGain
#print axioms majorize
end Poisson.Limits
