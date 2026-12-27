import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveWaringAndMahler.LikePowers

theorem cubicWitness : (3:ℕ)^3+4^3+5^3 = 6^3 := by norm_num

theorem equalPairs : (59:ℕ)^4+158^4 = 133^4+134^4 := by norm_num

theorem fryeFourth : (95800:ℕ)^4+217519^4+414560^4 = 422481^4 := by norm_num

theorem elkiesFourth : (2682440:ℕ)^4+15365639^4+18796760^4 = 20615673^4 := by norm_num

theorem landerParkin : (27:ℕ)^5+84^5+110^5+133^5 = 144^5 := by norm_num

theorem ramanujanForm (x y : ℤ) :
    (3*x^2+5*x*y-5*y^2)^3 + (4*x^2-4*x*y+6*y^2)^3 +
      (5*x^2-5*x*y-3*y^2)^3 = (6*x^2-4*x*y+4*y^2)^3 := by ring

theorem primitiveSlice (t g : ℤ) (ha : g ∣ 3*(42*t)^2+5*(42*t)-5)
    (hb : g ∣ 4*(42*t)^2-4*(42*t)+6) (hc : g ∣ 5*(42*t)^2-5*(42*t)-3) :
    g ∣ 1 := by
  have he : g ∣ 42 := by
    convert dvd_sub (dvd_mul_of_dvd_right hb 5) (dvd_mul_of_dvd_right hc 4) using 1
    ring
  convert dvd_sub (dvd_add ha hb)
    (dvd_mul_of_dvd_left he (t*(7*(42*t)+1))) using 1
  ring

/-- Unbounded fourth coordinate with a primitive positive tuple. -/
theorem infinitelyManyCubics (N : ℤ) :
    ∃ a b c d : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ N < d ∧
      a^3+b^3+c^3 = d^3 ∧ (∀ g : ℤ, g ∣ a → g ∣ b → g ∣ c → g ∣ d → g ∣ 1) := by
  let t := |N|+1
  let x := 42*t
  have hx : 42 ≤ x := by unfold x t; linarith [abs_nonneg N]
  have hn : N < x := by unfold x t; linarith [le_abs_self N,abs_nonneg N]
  refine ⟨3*x^2+5*x-5,4*x^2-4*x+6,5*x^2-5*x-3,6*x^2-4*x+4,
    by nlinarith,by nlinarith,by nlinarith,by nlinarith,by nlinarith,?_,?_⟩
  · simpa using ramanujanForm x 1
  · exact fun g ha hb hc _ => primitiveSlice t g ha hb hc

theorem cancellingTerms (x y : ℤ) (k : ℕ) (h : Odd k) :
    x^k+(-x)^k+y^k = y^k := by rw [h.neg_pow];ring

theorem scalingLaw {m : ℕ} (x : Fin m → ℤ) (y t : ℤ) (k : ℕ) :
    (∑ i, (t*x i)^k)-(t*y)^k = t^k*((∑ i, (x i)^k)-y^k) := by
  simp only [mul_pow,mul_sub,Finset.mul_sum]

theorem scaledEquality {m : ℕ} (x : Fin m → ℤ) (y t : ℤ) (k : ℕ)
    (h : (∑ i, (x i)^k) = y^k) :
    (∑ i, (t*x i)^k) = (t*y)^k := by
  apply sub_eq_zero.mp
  rw [scalingLaw,h,sub_self,mul_zero]

theorem nonprimitiveQuartics (N : ℕ) :
    ∃ t : ℕ, 1 < t ∧ N < t*422481 ∧
      (t*95800)^4+(t*217519)^4+(t*414560)^4 = (t*422481)^4 := by
  refine ⟨N+2,by omega,by omega,?_⟩
  simp only [mul_pow,← mul_add,fryeFourth]

end EffectiveWaringAndMahler.LikePowers

#print axioms EffectiveWaringAndMahler.LikePowers.cubicWitness
#print axioms EffectiveWaringAndMahler.LikePowers.equalPairs
#print axioms EffectiveWaringAndMahler.LikePowers.fryeFourth
#print axioms EffectiveWaringAndMahler.LikePowers.elkiesFourth
#print axioms EffectiveWaringAndMahler.LikePowers.landerParkin
#print axioms EffectiveWaringAndMahler.LikePowers.ramanujanForm
#print axioms EffectiveWaringAndMahler.LikePowers.primitiveSlice
#print axioms EffectiveWaringAndMahler.LikePowers.infinitelyManyCubics
#print axioms EffectiveWaringAndMahler.LikePowers.cancellingTerms
#print axioms EffectiveWaringAndMahler.LikePowers.scalingLaw
#print axioms EffectiveWaringAndMahler.LikePowers.scaledEquality
#print axioms EffectiveWaringAndMahler.LikePowers.nonprimitiveQuartics
