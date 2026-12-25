import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MissingDigitOpt

/-- The two fragments of a surviving frequency share the reduced divisor. -/
theorem common_factor (j n q u v B t : ℤ) (hq : q ≠ 0)
    (he : j*n = u*B+v) (hs : q*u = n*t) (hc : IsCoprime q t) :
    ∃ h : ℤ, n = q*h ∧ h ∣ u ∧ h ∣ v := by
  have hdiv : q ∣ n := hc.dvd_of_dvd_mul_right ⟨u,hs.symm⟩
  obtain ⟨h,hh⟩ := hdiv
  have hu : u = h*t := mul_left_cancel₀ hq (by rw [hs,hh,mul_assoc])
  refine ⟨h,hh,⟨t,hu⟩,j*q-t*B,?_⟩
  rw [hh,hu] at he
  linear_combination -he

/-- A large family of points on one line forces a large common divisor. -/
theorem large_divisor (q n K D : ℝ) (hq : 0 < q) (hD : 0 < D)
    (hn : K ≤ n) (h : q ≤ D) (hk : 0 ≤ K) : K/D ≤ n/q := by
  rw [div_le_div_iff₀ hD hq]
  exact mul_le_mul hn h hq.le (hk.trans hn)

/-- Projected square mass factors over nonzero frequencies. -/
theorem separate {ι κ : Type*} [DecidableEq κ] (s : Finset ι) (t : Finset κ)
    (a : ι → ℝ) (b : κ → ℝ) (f : ι → Finset κ) (C : ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i)
    (h : ∀ i ∈ s, ∑ j ∈ t ∩ f i, b j ≤ C) :
    ∑ i ∈ s, ∑ j ∈ t ∩ f i, a i*b j ≤ (∑ i ∈ s, a i)*C := by
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (ha i hi)

/-- A convex cost is largest at an extreme input state. -/
theorem two_states (x y p a b : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1)
    (hx : x ≤ a) (hy : y ≤ b) :
    p*x + (1-p)*y ≤ max a b := by
  have h := mul_le_mul_of_nonneg_left (hx.trans (le_max_left a b)) hp
  have k := mul_le_mul_of_nonneg_left (hy.trans (le_max_right a b)) (sub_nonneg.mpr hu)
  linarith

theorem delete_budget (I r d G : ℝ) (hz : 2*G ≤ I-r-d)
    (hp : 7*G ≤ I-6*d) :
    r+2*G ≤ I-d ∧ 6*(G+d) ≤ I-G := by constructor <;> linarith

theorem cover_mass {ι : Type*} (s : Finset ι) (f : ι → ℝ) (a : ℝ)
    (hc : s.card ≤ 6) (ha : 0 < a) (hm : 6*a ≤ ∑ i ∈ s, f i) :
    ∃ i ∈ s, a ≤ f i := by
  by_contra! hn
  have h : s.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] at hm
    linarith
  have hi := Finset.sum_lt_sum_of_nonempty h hn
  rw [Finset.sum_const, nsmul_eq_mul] at hi
  have h6 : (s.card : ℝ) ≤ 6 := by exact_mod_cast hc
  nlinarith only [hi, hm, mul_le_mul_of_nonneg_right h6 ha.le]

theorem monotone_partition (x y M g s t a b : ℝ) (hx : x ≤ y)
    (h : b ≤ a) :
    (a*M+s*x) + (b*g+t*(1-x)) - ((a*M+s*y) + (b*g+t*(1-y))) =
      (t-s)*(y-x) ∧ b*y + a*(1-y) ≤ b*x+a*(1-x) := by
  constructor
  · ring
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr h)]

theorem nonary_saving (rho J : ℚ) (hr : rho ≤ 32154100/10^10) (hj : J ≤ 998509/10^10) :
    15/10^6 < ((1/4)*((4-169/50)*(67/10^4)-rho)-2*J)/(1/4+2) := by norm_num at *; linarith

end MissingDigitOpt
#print axioms MissingDigitOpt.common_factor
#print axioms MissingDigitOpt.large_divisor
#print axioms MissingDigitOpt.separate
#print axioms MissingDigitOpt.two_states
#print axioms MissingDigitOpt.delete_budget
#print axioms MissingDigitOpt.cover_mass
#print axioms MissingDigitOpt.monotone_partition
#print axioms MissingDigitOpt.nonary_saving
