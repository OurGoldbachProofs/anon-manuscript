import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ClippedSurvival

/-- Coupling on a finite probability space. -/
theorem reflection {ι : Type} (s : Finset ι) (v w : ι → ℝ)
    (h : ∀ i ∈ s, v i ≤ 1) (k : ∀ i ∈ s, w i ≤ 1)
    (m : ∑ i ∈ s, w i = ∑ i ∈ s, v i) :
    2 * (∑ i ∈ s, v i) - s.card ≤ ∑ i ∈ s, v i * w i := by
  calc
    _ = ∑ i ∈ s, (v i + w i - 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, m]
      simp [two_mul]
    _ ≤ _ := Finset.sum_le_sum fun i hi => by
      nlinarith only [mul_nonneg (sub_nonneg.mpr (h i hi)) (sub_nonneg.mpr (k i hi))]

/-- Unconstrained branch of the optimized quadratic. -/
theorem interior {c : ℝ} (hc : 1 ≤ c) (v : ℝ) :
    2*v-c*v^2 ≤ 2*c⁻¹-c*(c⁻¹)^2 ∧ 2*c⁻¹-c*(c⁻¹)^2 = c⁻¹ ∧ c⁻¹ ≤ 1 := by
  have hp : 0 < c := by linarith
  have ht : 2*c⁻¹-c*(c⁻¹)^2 = c⁻¹ := by field_simp; ring
  rw [ht]
  refine ⟨?_, rfl, ?_⟩
  · rw [← one_div, le_div_iff₀ hp]
    nlinarith only [sq_nonneg (c*v-1)]
  · rw [← one_div, div_le_iff₀ hp]
    linarith

theorem endpoint {c v : ℝ} (hc : 0 ≤ c) (hu : c ≤ 1) (h : v ≤ 1) :
    2*v-c*v^2 ≤ 2-c := by
  nlinarith only [mul_nonneg hc (sq_nonneg (v-1)),
    mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h)]

theorem tangent {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    y^3/(a*y+b)^2 + y^2*(a*y+3*b)/(a*y+b)^3 * (x-y) ≤ x^3/(a*x+b)^2 := by
  have hyb : 0 < a*y+b := by positivity
  have hxb : 0 < a*x+b := by positivity
  field_simp
  have hv : 0 ≤ b^2*(x-y)^2*((3*a*y+b)*x+2*b*y) := by positivity
  linarith only [hv]

theorem interpolate {a b x y t : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hl : 0 ≤ t) (hu : t ≤ 1) :
    let z := (1-t)*x + t*y
    (1-t)*(x/(a*x+b)) + t*(y/(a*y+b)) ≤ z/(a*z+b) := by
  dsimp
  have e := sub_nonneg.mpr hu
  have p : 0 < a*x+b := by positivity
  have q : 0 < a*y+b := by positivity
  have r : 0 < a*((1-t)*x+t*y)+b := by positivity
  field_simp
  have hv := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha hb.le) hl) e) (sq_nonneg (x-y))
  linarith only [hv]

end ClippedSurvival

#print axioms ClippedSurvival.reflection
#print axioms ClippedSurvival.interior
#print axioms ClippedSurvival.endpoint
#print axioms ClippedSurvival.tangent
#print axioms ClippedSurvival.interpolate
