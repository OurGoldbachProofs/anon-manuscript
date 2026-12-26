import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MissingDigitSub

theorem lower_product (a b l m u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : l ≤ a) (hm : m ≤ b) (hu : a ≤ u) (hv : b ≤ v) :
    l*v+u*m-u*v ≤ a*b := by
  have hv' := mul_le_mul_of_nonneg_right hl (hb.trans hv)
  have hu' := mul_le_mul_of_nonneg_left hm (ha.trans hu)
  nlinarith only [hv', hu', mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)]

theorem vector_mass (a b t l : ℚ) (ht : t ≤ 8971/100000) (hl : l ≤ 4667/10000)
    (ha : 1-2*t ≤ a) (hb : b ≤ 1+l+t) : 8/100 < 2*a-b := by linarith

/-- Parametrization of all labels on one lattice line. -/
theorem line_labels (q n u v t j B : ℤ) (hq : 0 < q) (hs : q*u=n*t)
    (hc : IsCoprime q t) (he : j*n=B*u+v) :
    ∃ h k : ℤ, n=q*h ∧ u=t*h ∧ v=k*h ∧ j*q=B*t+k := by
  obtain ⟨h, hh⟩ := (hc.dvd_of_dvd_mul_right (show q ∣ n*t from ⟨u, hs.symm⟩))
  have hu : u=t*h := mul_left_cancel₀ hq.ne' (by rw [hs, hh]; ring)
  refine ⟨h,j*q-B*t,hh,hu,?_,by ring⟩
  rw [hh,hu] at he
  linear_combination -he

/-- Sum over the common factor before summing the two frequency labels. -/
theorem line_energy {ι κ η : Type*} (s : Finset ι) (t : Finset κ) (r : Finset η)
    (A : ι → η → ℝ) (B : κ → η → ℝ) :
    (∑ i ∈ s, ∑ j ∈ t, (∑ h ∈ r, A i h * B j h)^2) ≤
      (∑ i ∈ s, ∑ h ∈ r, (A i h)^2)*(∑ j ∈ t, ∑ h ∈ r, (B j h)^2) := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => Finset.sum_mul_sq_le_sq_mul_sq r (A i) (B j)

theorem rank_budget (I d x u : ℝ) (he : u=x/2+I+d-1/2)
    (hu : u ≤ 2*d) : u+x ≤ 1+4*d-2*I := by linarith

theorem natural_boxes (I d x u r : ℝ) (he : u=x/2+I+d-1/2)
    (hu : u ≤ 2*d) (hr : 27/100 ≤ r) (ht : r ≤ 371/1000)
    (hc : min r (min (1-2*r) (1/3)) ≤ u+x) : I-3/8 ≤ 2*d := by
  have h : 1/4 ≤ min r (min (1-2*r) (1/3)) := by
    exact le_min (by linarith) (le_min (by linarith) (by norm_num))
  linarith [rank_budget I d x u he hu]

theorem gap_exponents (r I a d : ℝ) (h : a+d < r) (k : r < I-2*a-d) :
    1+r-2*(I-a) < 1-I-d ∧ 1-r-(I-a) < 1-I-d := by constructor <;> linarith

theorem octal_margin (rho J : ℚ) (h : rho ≤ 503788/10^8) (k : J ≤ 90987/10^8) :
    13/10^6 < ((4-334/100)*(1045/10^5)-rho-2*J)/3 := by linarith

theorem decimal_margin (rho J : ℚ) (h : rho ≤ 824177/10^8) (k : J ≤ 1384665/10^8) :
    10866/10^6 < (9*((4-14/5)*(205/10^4)-rho)-2*J)/11 := by linarith

theorem endpoint_margin (rho J : ℚ) (h : rho ≤ 1272386/10^8) (k : J ≤ 3274106/10^8) :
    20188/10^6 < (15*((4-13/5)*(2855/10^5)-rho)-2*J)/17 := by linarith

end MissingDigitSub
#print axioms MissingDigitSub.lower_product
#print axioms MissingDigitSub.vector_mass
#print axioms MissingDigitSub.line_labels
#print axioms MissingDigitSub.line_energy
#print axioms MissingDigitSub.rank_budget
#print axioms MissingDigitSub.natural_boxes
#print axioms MissingDigitSub.gap_exponents
#print axioms MissingDigitSub.octal_margin
#print axioms MissingDigitSub.decimal_margin
#print axioms MissingDigitSub.endpoint_margin
