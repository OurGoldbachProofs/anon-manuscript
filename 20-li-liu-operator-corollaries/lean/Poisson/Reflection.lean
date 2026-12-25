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


theorem twoPrices (m n d u v a b : ℝ) (hm : 0 < m) (hd : 0 < m*n-d^2) :
    2*(a*u+b*v)-m*u^2-n*v^2-2*d*u*v ≤
      (n*a^2+m*b^2-2*d*a*b)/(m*n-d^2) := by
  apply (le_div_iff₀ hd).mpr
  apply le_of_mul_le_mul_left _ hm
  nlinarith only [mul_nonneg hd.le (sq_nonneg (m*u+d*v-a)),
    sq_nonneg ((m*n-d^2)*v+d*a-m*b)]

theorem saving (m n d a b : ℝ) (hm : 0 < m) (hn : 0 < n)
    (hd : 0 < m*n-d^2) :
    a^2/m+b^2/n - (n*a^2+m*b^2-2*d*a*b)/(m*n-d^2) =
    (2*d*a*b-d^2*(a^2/m+b^2/n))/(m*n-d^2) := by
  field_simp
  ring

theorem qDiscount (m n q a b : ℝ) :
    2*(q*a*b/2)*a*b-(q*a*b/2)^2*(a^2/m+b^2/n) =
      a^2*b^2*q*(1-q*(a^2/m+b^2/n)/4) := by ring

theorem upperSlope (m n q u v : ℝ) (hm : 0 < m) (hq : 0 ≤ q)
    (hv : 0 ≤ v) (ha : q*u ≤ 2*m)
    (hd : 0 < m*n-u*v*q^2/4) :
    (n-v*q/2)/(m*n-u*v*q^2/4) ≤ 1/m := by
  rw [div_le_div_iff₀ hd hm]
  nlinarith only [mul_nonneg (mul_nonneg hq hv) (sub_nonneg.mpr ha)]

theorem localVolume (r h x t : ℝ) :
    let P := fun z => r*(r-h)*z + h*z^2/2-z^3/3
    P x - P (x-t) = t*((r-x)*(r-h+x)-t*(h/2-x)-t^2/3) := by
  dsimp
  ring

theorem concave (A B C a b t : ℝ) (h : A ≤ 0) (ht : 0 ≤ t) (hu : t ≤ 1)
    (hl : 0 ≤ A*a^2+B*a+C) (hr : 0 ≤ A*b^2+B*b+C) :
    let s := (1-t)*a+t*b
    0 ≤ A*s^2+B*s+C := by
  dsimp
  nlinarith only [mul_nonneg ht hr, mul_nonneg (sub_nonneg.mpr hu) hl,
    mul_nonneg (neg_nonneg.mpr h)
      (mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hu)) (sq_nonneg (a-b)))]

theorem payCross (D E C x y : ℝ) (hd : 0 < D) (he : C^2 ≤ 4*D*E) :
    C*x*y ≤ D*x^2+E*y^2 := by
  apply le_of_mul_le_mul_left _ hd
  nlinarith only [sq_nonneg (2*D*x-C*y),mul_le_mul_of_nonneg_right he (sq_nonneg y)]

theorem necessity (L x G F : ℝ) (hl : 1 < L) (hx : 0 ≤ x)
    (hg : 0 < G) (h : F ≤ L*G) (win : G < (2*x/(1+2*x))*F) :
    1/(2*(L-1)) < x := by
  rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity)] at win
  rw [div_lt_iff₀ (by linarith)]
  apply lt_of_mul_lt_mul_right _ hg.le
  nlinarith only [win, mul_le_mul_of_nonneg_left h hx]

#print axioms pair
#print axioms pairing
#print axioms sumCost
#print axioms coupled
#print axioms discount
#print axioms twoPrices
#print axioms saving
#print axioms qDiscount
#print axioms upperSlope
#print axioms localVolume
#print axioms concave
#print axioms payCross
#print axioms necessity
end Poisson.Reflection
