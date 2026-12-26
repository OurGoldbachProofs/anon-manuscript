module

public import GRHDeep.APDiscrepancy

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeep.AP
noncomputable section
open Real Filter MeasureTheory GRHPillars
open scoped Topology

variable {q a : ℕ} {x y : ℝ}

def edge (x : ℝ) : ℝ := 4 * 10^18 * log x / √x

def tail (x : ℝ) : ℝ := 2 * (4 * 10^18) * (log x + 2) / √x

def density (x : ℝ) : ℝ := 4 * 10^18 * √x * log x / x^2

theorem edge_bound (hg : PrimitiveGRH) (hx : 2 ≤ x) (hq : 1 ≤ q) (ha : a.Coprime q) :
    |x⁻¹ * discrepancy q a x| ≤ edge x := by
  have hx0 : 0 < x := by linarith
  rw [abs_mul, abs_of_pos (inv_pos.mpr hx0)]
  refine (mul_le_mul_of_nonneg_left (discrepancy_bound hg hx hq ha) (by positivity)).trans_eq ?_
  unfold edge
  field_simp
  rw [sq_sqrt hx0.le]

theorem tail_deriv (hx : 2 ≤ x) :
    HasDerivAt (fun t => -tail t) (density x) x := by
  have hx0 : 0 < x := by linarith
  have hs : 0 < √x := sqrt_pos_of_pos hx0
  have hd := (((((hasDerivAt_log hx0.ne').add_const 2).const_mul
    (2 * (4 * 10^18))).div ((hasDerivAt_id' x).sqrt hx0.ne') hs.ne')).neg
  convert hd using 1
  · rfl
  unfold density
  field_simp
  rw [sq_sqrt hx0.le]
  ring_nf
  rw [show √x ^ 4 = x ^ 2 by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_sqrt hx0.le], mul_comm]

theorem tail_int (hx : 2 ≤ x) (hxy : x ≤ y) :
    IntervalIntegrable density volume x y := by
  refine ContinuousOn.intervalIntegrable fun t ht => ContinuousAt.continuousWithinAt ?_
  rw [Set.uIcc_of_le hxy] at ht
  have ht0 : t ≠ 0 := by linarith [ht.1]
  have ht2 : t^2 ≠ 0 := pow_ne_zero _ ht0
  unfold density
  fun_prop

/-- Integrate the absolute majorant on a finite interval before taking any limit. -/
theorem integral_bound (hg : PrimitiveGRH) (hx : 2 ≤ x) (hxy : x ≤ y)
    (hq : 1 ≤ q) (ha : a.Coprime q) :
    |∫ t in x..y, deriv (fun u : ℝ => u⁻¹) t * discrepancy q a t| ≤ tail x - tail y := by
  have hi := tail_int hx hxy
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le hxy (g := density)
    (Eventually.of_forall fun t ht => ?_) hi).trans_eq ?_
  · rw [Real.norm_eq_abs, deriv_inv, abs_mul, abs_neg, abs_inv, abs_of_nonneg (sq_nonneg _)]
    unfold density
    rw [mul_comm, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (discrepancy_bound hg (hx.trans ht.1.le) hq ha) (sq_nonneg _)
  have hd : ∀ t ∈ Set.uIcc x y, HasDerivAt (fun u => -tail u) (density t) t := by
    rw [Set.uIcc_of_le hxy]
    exact fun _ ht => tail_deriv (hx.trans ht.1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  ring

theorem increment (hg : PrimitiveGRH) (hx : 2 ≤ x) (hxy : x ≤ y)
    (hq : 1 ≤ q) (ha : a.Coprime q) :
    |centered q a y - centered q a x| ≤ edge x + tail x := by
  rw [centered_diff q a hx hxy]
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans
    (add_le_add (edge_bound hg (hx.trans hxy) hq ha) (edge_bound hg hx hq ha)))
    (integral_bound hg hx hxy hq ha)).trans ?_)
  have hl := half_log (hx.trans hxy)
  have hy : edge y ≤ tail y := by
    unfold edge tail
    exact div_le_div_of_nonneg_right (by linarith) (sqrt_nonneg _)
  linarith only [hy]

theorem edge_zero : Tendsto edge atTop (𝓝 0) := by
  have h := ((isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).tendsto_div_nhds_zero
    ).const_mul (4 * 10^18)
  unfold edge
  simpa only [sqrt_eq_rpow, ← mul_div_assoc, mul_zero] using h

theorem cauchy (hg : PrimitiveGRH) (hq : 1 ≤ q) (ha : a.Coprime q) :
    Cauchy (Filter.map (centered q a) atTop) := by
  refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩
  have ht := edge_zero.eventually_lt_const (show 0 < ε / 11 by positivity)
  have small {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) (hs : edge x < ε / 11) :
      dist (centered q a y) (centered q a x) < ε := by
    have h : tail x ≤ 10 * edge x := by
      unfold tail edge
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith only [half_log hx]) (sqrt_nonneg _)
    rw [Real.dist_eq]
    exact (increment hg hx hxy hq ha).trans_lt (by linarith)
  refine ⟨centered q a '' {x | 2 ≤ x ∧ edge x < ε / 11},
    image_mem_map ((eventually_ge_atTop 2).and ht), ?_⟩
  rintro _ ⟨x, ⟨hx, hs⟩, rfl⟩ _ ⟨y, ⟨hy, ht'⟩, rfl⟩
  rcases le_total y x with h|h
  · exact small hy h ht'
  rw [dist_comm]
  exact small hx h hs

end
end GRHDeep.AP
