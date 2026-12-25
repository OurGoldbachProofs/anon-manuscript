import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

open scoped MeasureTheory

namespace Thin

/-- Two displacement equations in the plane of the lifted directions. -/
theorem resonance (a b c d p r u x y k l : ℝ)
    (h₁ : a*p+b*r = u*k) (h₂ : c*p+d*r = u*l) :
    (a*d-b*c)*(u*x-p) = u*(d*(a*x+b*y-k)-b*(c*x+d*y-l)) ∧
    (a*d-b*c)*(u*y-r) = u*(a*(c*x+d*y-l)-c*(a*x+b*y-k)) := by
  constructor
  · linear_combination -d*h₁ + b*h₂
  · linear_combination c*h₁ - a*h₂

theorem disk_radius (D m u w v s e : ℝ) (hm : 0 < m) (hu : 0 < u)
    (hd : m*u ≤ D) (hw : |w| ≤ s) (hv : |v| ≤ s)
    (h : D * (u * e) = u * (w - v)) :
    |e| ≤ 2*s / (m*u) := by
  have hpos := mul_pos hm hu
  have hD := hpos.trans_le hd
  have h' : D * e = w - v := by
    apply mul_left_cancel₀ hu.ne'
    rw [← h]
    ring
  apply (le_div_iff₀ hpos).mpr
  calc
    |e| * (m * u) ≤ |e| * D := mul_le_mul_of_nonneg_left hd (abs_nonneg _)
    _ = |w-v| := by rw [← h', abs_mul, abs_of_pos hD, mul_comm]
    _ ≤ 2*s := by linarith only [abs_sub w v, hw, hv]

/-- Mixed coefficient in the non-diagonal free-factor translate. -/
def phase (a b c u v w : ℝ) : ℝ :=
  (a*u^2+b*u*v+c*v^2) - (a*u^2+b*u*w+c*w^2)

theorem phase_diff (a b c u v w i j l h : ℝ) :
    phase a b c (u+h*i) (v+h*j) (w+h*l) +
    phase a b c (u-h*i) (v-h*j) (w-h*l) - 2*phase a b c u v w =
      2*h^2*(j-l)*(b*i+c*(j+l)) := by
  unfold phase
  ring

/-- Only a small collection of lifted directions or a disk can remain.
    The two costs are added after integration. -/
theorem two_regions (sparse disks total cap err : ℝ)
    (h : total ≤ sparse + disks) (h₁ : sparse ≤ cap * err^2)
    (h₂ : disks ≤ cap * err^2) : total ≤ 2 * cap * err^2 := by
  linarith only [h,h₁,h₂]

theorem balanced_block (r : ℚ) (lo : 1/6 ≤ r) (hi : r ≤ 1/3) :
    1/12 ≤ r/2 ∧ 1/12 ≤ (1/2-r)/2 ∧
    1/12 ≤ 1/4-2*(1/12) := by
  constructor
  · linarith
  constructor
  · linarith
  norm_num

theorem angle_budget (q t w : ℚ) (ht : 0 ≤ t)
    (hqt : q+t ≤ 1/9) (hw : w ≤ max t (1/36)) :
    11/12+(q+t)/2 ≤ 1-1/36 ∧
    1/2+(7/12)/2+q+w ≤ 1-1/36 ∧
    3/4+q+t ≤ 1-1/36 ∧
    1/2+1/6+(q+t)/2 ≤ 1-1/36 := by
  rcases le_max_iff.mp hw with h | h <;> repeat' first | constructor | linarith

theorem exponent_optimal (s d : ℚ) (h : 1/3 ≤ 1/2-2*s)
    (h' : d + (4*d)/2 ≤ s) : d ≤ 1/36 := by
  linarith

theorem bessel_budget (d : ℚ) (h : 1/36 ≤ d) :
    2*(1-d)+1-2 ≤ 17/18 := by
  linarith

theorem short_digit_budget (a g h t : ℚ) (ht : 0 ≤ t)
    (b : ℚ) (hb : b ≤ 2*a+2*h-g) :
    1/2 + (1-t)*(1+2*a) + (1-t)*(1-g) - 2*(1-t)*(1-h) + t*b ≤
      1/2 + 2*a+2*h-g := by
  linarith only [mul_le_mul_of_nonneg_left hb ht]

theorem signed_disk (a H : ℝ)
    (h₁ : 54/100-a ≤ H) (h₂ : 35/100+a ≤ H) :
    128/100*(1+a) < 323/100*H := by
  linarith only [h₁,h₂]

/-- L1 iteration via the positive test vector 1 + c sin. -/
theorem digit_step {ι : Type*} (S : Finset ι) (w f s : ι → ℝ)
    (a c r M t : ℝ) (hc : 0 ≤ c) (hM : 0 ≤ M)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hf : ∀ i ∈ S, f i ≤ M*(1+c*s i))
    (h₁ : ∑ i ∈ S, w i ≤ 2+a*t)
    (h₂ : ∑ i ∈ S, w i * s i ≤ r+t)
    (he : a+c = (2+c*r)*c) :
    ∑ i ∈ S, w i * f i ≤ (M*(2+c*r))*(1+c*t) := by
  calc
    _ ≤ ∑ i ∈ S, M*(w i + c*(w i * s i)) := by
      apply Finset.sum_le_sum
      intro i hi
      exact (mul_le_mul_of_nonneg_left (hf i hi) (hw i hi)).trans_eq (by ring)
    _ = M*((∑ i ∈ S, w i) + c*(∑ i ∈ S, w i*s i)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ M*((2+a*t) + c*(r+t)) :=
      mul_le_mul_of_nonneg_left (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ hc)) hM
    _ = _ := by linear_combination M*t*he

/-- Pointwise step for the unrestricted energy estimate.
    u is the squared centered prime sum, v the normalized target modulus. -/
theorem energy_step (u v t A : ℝ) (n : ℕ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ht : 0 < t) (hA : 0 < A) :
    (4*A*t^n)*(u*v) ≤ (4*A*t^n)*(t*u+A*u^2) + v^(n+2) := by
  have hn : 0 ≤ 4*A*t^n := by positivity
  rcases le_total v t with h | h
  · have h₀ : u*v ≤ t*u+A*u^2 := by
      linarith only [mul_le_mul_of_nonneg_left h hu, mul_nonneg hA.le (sq_nonneg u)]
    exact (mul_le_mul_of_nonneg_left h₀ hn).trans (le_add_of_nonneg_right (by positivity))
  · have h₀ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le h n) (sq_nonneg v)
    rw [pow_add]
    linarith only [h₀, mul_nonneg (pow_nonneg ht.le n) (sq_nonneg (2*A*u-v)),
      mul_nonneg hn (mul_nonneg ht.le hu)]

/-- The energy lower bound holds for every order with the same two budgets. -/
theorem centered_energy {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (u v : Ω → ℝ) (n : ℕ) (t A : ℝ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x) (ht : 0 < t) (hA : 0 < A)
    (i₁ : MeasureTheory.Integrable u μ)
    (i₂ : MeasureTheory.Integrable (fun x => u x ^ 2) μ)
    (i₃ : MeasureTheory.Integrable (fun x => v x ^ (n+2)) μ)
    (i₄ : MeasureTheory.Integrable (fun x => u x * v x) μ) :
    4*A*t^n * ((∫ x, u x * v x ∂μ) - t*(∫ x, u x ∂μ) - A*(∫ x, u x ^ 2 ∂μ)) ≤
      ∫ x, v x ^ (n+2) ∂μ := by
  have hi := (i₁.const_mul t).add (i₂.const_mul A)
  have H := MeasureTheory.integral_mono (i₄.const_mul (4*A*t^n))
    ((hi.const_mul (4*A*t^n)).add i₃) (fun x => energy_step _ _ t A n (hu x) (hv x) ht hA)
  rw [MeasureTheory.integral_add' (hi.const_mul (4*A*t^n)) i₃,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add' (i₁.const_mul t) (i₂.const_mul A),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at H
  linarith only [H]

/-- Centering two factors before multiplying. -/
theorem centered_pair (s t m n : ℂ) :
    s*t - m*n = (s-m)*(t-n) + (s-m)*n + m*(t-n) := by ring

/-- Parseval with the constant character removed, conditional on a common
    coset cap. Equality is possible for profiles supported on full cosets. -/
theorem quotient_energy {ι : Type*} (S : Finset ι) (c : ι → ℝ) (B : ℝ)
    (h : ∀ i ∈ S, 0 ≤ c i ∧ c i ≤ B) :
    (S.card : ℝ)*(∑ i ∈ S, (c i)^2) - (∑ i ∈ S, c i)^2 ≤
      (∑ i ∈ S, c i)*((S.card : ℝ)*B - (∑ i ∈ S, c i)) := by
  have h₀ : ∑ i ∈ S, (c i)^2 ≤ B * ∑ i ∈ S, c i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [sq]
    exact mul_le_mul_of_nonneg_right (h i hi).2 (h i hi).1
  linarith only [mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α := ℝ) S.card)]

end Thin
#print axioms Thin.resonance
#print axioms Thin.disk_radius
#print axioms Thin.phase_diff
#print axioms Thin.two_regions
#print axioms Thin.balanced_block
#print axioms Thin.angle_budget
#print axioms Thin.exponent_optimal
#print axioms Thin.bessel_budget
#print axioms Thin.short_digit_budget
#print axioms Thin.signed_disk
#print axioms Thin.digit_step
#print axioms Thin.energy_step
#print axioms Thin.centered_energy
#print axioms Thin.centered_pair
#print axioms Thin.quotient_energy
