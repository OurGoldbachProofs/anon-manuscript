import Poisson.StateBlend

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace Poisson.Events.Blend

/-- Units are 10⁻⁸ for proportions, 10⁻¹² for margins, 10⁻¹³ for prices. -/
def combineGain (b t : ℚ) (p r d g s e h diff : ℕ) : ℚ :=
  t*((g:ℚ)+b*d*((r:ℚ)-p)/10^9)+
  (1-t)*((h:ℚ)+b*e*((s:ℚ)-p)/10^9)+
  t*(1-t)*diff

theorem halfBlend :
    (0:ℚ) < 2/5 ∧ (0:ℚ) < 443/500 ∧ (443/500:ℚ) < 1 ∧
    (2612154:ℕ) < 2612253 ∧ (2606315:ℕ) < 2612253 ∧ (0:ℚ) < 11576 ∧
    11576 < combineGain (2/5) (443/500) 2612253 2612154 36199311892616 24109 2606315 36116095203546 15303 109280855 :=
  by decide +kernel
#print axioms halfBlend

theorem twoBlend :
    (0:ℚ) < 4/9 ∧ (0:ℚ) < 73/125 ∧ (73/125:ℚ) < 1 ∧
    (12668425:ℕ) < 12669060 ∧ (12667805:ℕ) < 12669060 ∧ (0:ℚ) < 3824 ∧
    3824 < combineGain (4/9) (73/125) 12669060 12668425 21132364998388 15996 12667805 21127554633992 17323 34463131 :=
  by decide +kernel
#print axioms twoBlend

theorem threeBlend :
    (0:ℚ) < 6/13 ∧ (0:ℚ) < 257/500 ∧ (257/500:ℚ) < 1 ∧
    (16700570:ℕ) < 16701077 ∧ (16700511:ℕ) < 16701077 ∧ (0:ℚ) < 7511 ∧
    7511 < combineGain (6/13) (257/500) 16701077 16700570 20369349491803 11889 16700511 20363983593468 16748 20130099 :=
  by decide +kernel
#print axioms threeBlend

theorem threeCharge (a t v p q r : ℝ) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hv : 0 ≤ v) (hu : 0 ≤ 1-t-v) :
    a*(t*p+v*q+(1-t-v)*r)^2 ≤ t*a*p^2+v*a*q^2+(1-t-v)*a*r^2 := by
  rw [← sub_nonneg]
  have he :
      t*a*p^2+v*a*q^2+(1-t-v)*a*r^2 - a*(t*p+v*q+(1-t-v)*r)^2 =
      a*(t*v*(p-q)^2+t*(1-t-v)*(p-r)^2+v*(1-t-v)*(q-r)^2) := by ring
  rw [he]
  exact mul_nonneg ha (add_nonneg
    (add_nonneg (mul_nonneg (mul_nonneg ht hv) (sq_nonneg _))
      (mul_nonneg (mul_nonneg ht hu) (sq_nonneg _)))
    (mul_nonneg (mul_nonneg hv hu) (sq_nonneg _)))

theorem threeTwo :
    let x : ℚ := 89/200
    let y : ℚ := 48/200
    let z : ℚ := 63/200
    let b : ℚ := 4/9
    let p : ℚ := 12669316
    0 < x ∧ 0 < y ∧ 0 < z ∧ x+y+z=1 ∧ 12669060 < p ∧
    (0:ℚ) < 8764 ∧
    8764 < x*(15996+b*21132364998388*(12668425-p)/10^9)+
           y*(17323+b*21127554633992*(12667805-p)/10^9)+
           z*(13315+b*21148230232494*(12668027-p)/10^9)+
           x*y*34463131+x*z*34956724+y*z*31192165 := by decide +kernel

#print axioms threeCharge
#print axioms threeTwo
end Poisson.Events.Blend
