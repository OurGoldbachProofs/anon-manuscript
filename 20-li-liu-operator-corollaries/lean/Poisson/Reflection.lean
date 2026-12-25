import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000

namespace Poisson.Reflection

/-- A paired coordinate has high variable w times the low variable. -/
theorem pair (x : ℝ) :
    (x*x+x*(-x))/2 = 0 ∧ (x*x-x*(-x))/2 = x^2 ∧ (-x)^2 = x^2 := by
  constructor
  · ring
  constructor <;> ring

/-- A Wick pairing with j cross pairs has conditional coefficient v*w^j.
    Each such pair costs at least one, including the limiting reflection. -/
theorem pairing (j : ℕ) (cost v : ℝ) (hj : (j:ℝ) ≤ cost) :
    (cost < 2 → (v+v*(-1:ℝ)^j)/2 = if j = 0 then v else 0) ∧
    (cost < 1 → (v-v*(-1:ℝ)^j)/2 = 0) ∧
    (cost < 2 → (v-v*(-1:ℝ)^j)/2 = if j = 1 then v else 0) := by
  have aux (h : cost < 2) : j = 0 ∨ j = 1 := by
    have a : j < 2 := by exact_mod_cast (hj.trans_lt h)
    omega
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · rcases aux h with rfl|rfl <;> norm_num
  · have z : j < 1 := by exact_mod_cast (hj.trans_lt h)
    have : j = 0 := by omega
    simp [this]
  · rcases aux h with rfl|rfl <;> norm_num

theorem sumCost {ι : Type} [Fintype ι] (fee : ι → ℝ) (count : ι → ℕ)
    (h : ∀ i, (count i:ℝ) ≤ fee i) :
    ((∑ i, count i : ℕ):ℝ) ≤ ∑ i, fee i := by
  push_cast
  exact Finset.sum_le_sum fun i _ => h i

/-- Complete both squares in the coupled child costs. -/
theorem coupled (m d u v a b : ℝ) (hm : 0 < m-d) (hp : 0 < m+d) :
    2*(a*u+b*v)-m*(u^2+v^2)-2*d*u*v ≤
      (m*(a^2+b^2)-2*d*a*b)/(m^2-d^2) := by
  have det : 0 < m^2-d^2 := by nlinarith only [mul_pos hm hp]
  apply (le_div_iff₀ det).mpr
  nlinarith only [mul_nonneg hm.le (sq_nonneg ((m+d)*(u+v)-(a+b))),
    mul_nonneg hp.le (sq_nonneg ((m-d)*(u-v)-(a-b)))]

theorem discount (m d a b : ℝ) (hm : 0 < m) (hd : d^2 < m^2) :
    (a^2+b^2)/m - (m*(a^2+b^2)-2*d*a*b)/(m^2-d^2) =
    (2*d*a*b-d^2*(a^2+b^2)/m)/(m^2-d^2) := by
  field_simp
  ring

theorem reflected (q m t : ℝ) (hq : 2 ≤ q) (hu : q ≤ 23/5)
    (hm : 213/100 ≤ m) (hr : t ≤ 1) :
    2*(1-t/(2*m)) ≤ q*(1-q*t/(4*m)) := by
  have h : 0 ≤ 4*m-(q+2)*t := by
    nlinarith only [hm,hu,mul_le_mul_of_nonneg_left hr (show 0 ≤ q+2 by linarith)]
  have hpos : 0 < m := by linarith
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr hq) h]

theorem constants (m : ℝ) (hm : 213/100 ≤ m) :
    0 < m-1/2 ∧ 1/(m-1/2) ≤ 614/1000 ∧
    (1/(m-1/2)-1/(m+1/2))/2 ≤ 117/1000 ∧
    (117/1000:ℝ)^2 < 4*(1/500)*(221/100-307/1000) ∧
    (23/5:ℝ)^2*(1/20)*(19/20) > 1 := by
  have h : 0 < m-1/2 := by linarith
  have h' : 0 < m+1/2 := by linarith
  refine ⟨h,?_,?_,by norm_num,by norm_num⟩
  · rw [div_le_iff₀ h]
    linarith
  · have ht : 0 < m*2-1 := by linarith
    field_simp
    nlinarith only [hm,sq_nonneg (m-213/100)]

theorem control (x y : ℝ) :
    117/1000*x*y + 307/1000*y^2 ≤ 1/500*x^2+221/100*y^2 := by
  nlinarith only [sq_nonneg (4*x-117*y),sq_nonneg y]

noncomputable def polyBudget (s : ℝ) : ℝ :=
  let m := 213/100+(2/25)*s
  let t := 1-2*s
  ((208/1000+2/25*s)*2*m-1)*m^2*(1-s)^2+(2*m-t)*(t^3/6-1/400)

theorem budget (s : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1/2) : 0 < polyBudget s := by
  unfold polyBudget
  by_cases h : s ≤ 1/4
  · let u := 4*s
    let v := 1-u
    have hu : 0 ≤ u := by unfold u; linarith
    have hv : 0 ≤ v := by unfold v u; linarith
    rw [show ((208/1000+2/25*s)*2*(213/100+2/25*s)-1)*(213/100+2/25*s)^2*(1-s)^2+
        (2*(213/100+2/25*s)-(1-2*s))*((1-2*s)^3/6-1/400) =
        897773/48000000*u^6+4757403/80000000*u^5*v+22918293/400000000*u^4*v^2+
        62024441/2000000000*u^3*v^3+13208899/250000000*u^2*v^4+
        1417371/25000000*u*v^5+3438691/187500000*v^6 by unfold v u; ring]
    rcases hu.eq_or_lt with h0|h0
    · have : 0 < v := by unfold v; linarith
      positivity
    · positivity
  · let u := 4*s-1
    let v := 1-u
    have hu : 0 < u := by unfold u; linarith
    have hv : 0 ≤ v := by unfold v u; linarith
    rw [show ((208/1000+2/25*s)*2*(213/100+2/25*s)-1)*(213/100+2/25*s)^2*(1-s)^2+
        (2*(213/100+2/25*s)-(1-2*s))*((1-2*s)^3/6-1/400) =
        19748953/250000000*u^6+224826669/500000000*u^5*v+973321853/1000000000*u^4*v^2+
        6247372837/6000000000*u^3*v^3+233934643/400000000*u^2*v^4+
        13198057/80000000*u*v^5+897773/48000000*v^6 by unfold v u; ring]
    positivity

theorem parent (s : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1/2) :
    let m := 213/100+2/25*s
    let t := 1-2*s
    (1/(2*m)+1/500+2)*(1-s)^2-(1-t/(2*m))*(t^3/6-1/400)/m^2 <
      (221/100+2/25*s)*(1-s)^2 := by
  have h := budget s hs ht
  unfold polyBudget at h
  dsimp at h ⊢
  have he : 0 < 213/100+2/25*s := by positivity
  field_simp
  linarith only [h]

theorem necessary (B x G F : ℝ) (hx : 0 ≤ x) (hg : 0 < G)
    (hb : B = 2*x/(1+2*x)) (h : F ≤ 221/100*G) (win : G < B*F) :
    50/121 < x := by
  have hb' : 0 ≤ B := hb ▸ (show 0 ≤ 2*x/(1+2*x) by positivity)
  have ine := win.trans_le (mul_le_mul_of_nonneg_left h hb')
  rw [hb, div_mul_eq_mul_div,lt_div_iff₀ (by positivity)] at ine
  by_contra! hc
  nlinarith only [ine,mul_le_mul_of_nonneg_right hc hg.le]
#print axioms pair
#print axioms pairing
#print axioms sumCost
#print axioms coupled
#print axioms discount
#print axioms reflected
#print axioms constants
#print axioms control
#print axioms budget
#print axioms parent
#print axioms necessary
end Poisson.Reflection
