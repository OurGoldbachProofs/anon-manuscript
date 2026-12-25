module

/- Mellin inversion follows GRHPillars.SharpPerron (Apache-2.0) with
   a fixed relative width and no approximation to a sharp cutoff. -/

public import GRHApplications.SmoothEstimate

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApplications.Smooth
noncomputable section
open Complex GRHPillars GRHPillars.Sharp GRHPillars.Contour ArithmeticFunction
open scoped Classical

variable {q : ℕ} [NeZero q] {X x : ℝ}

theorem ramp_formula (hg : PrimitiveGRH) (χ : DirichletCharacter ℂ q) (hX : 8 ≤ X)
    (hx : 1 ≤ x) :
    (∑' n, twist χ n * ramp x x n) =
      (if χ = 1 then (1:ℂ) else 0) * ((x + x/2 : ℝ) : ℂ) +
      synth (line X) (spectrum X (B χ X)) x := by
  have hx0 : 0 < x := by linarith
  have hflag : (if χ = 1 then (1 : ℂ) else 0) = principalFlag χ := by
    by_cases hχ : χ = 1 <;> simp [principalFlag, hχ]
  have he (n : ℕ) : twist χ n = Perron.twistedCoefficient χ n := rfl
  simp_rw [ramp_eq, he, hflag]
  rw [Perron.smoothed_twist_eq_vertical χ hx0 hx0,
    shift_line χ (all_of_primitive hg) explicit_log_control.1 explicit_log_control.2
      (line_mem hX).1 (line_mem hX).2 hx hx0,
    smul_add, smul_smul, Perron.kernel_at_one hx0]
  have hp : (1 / (2 * Real.pi)) * (2 * Real.pi) = 1 := by field_simp [Real.pi_pos.ne']
  rw [hp, one_smul, add_comm]
  unfold synth spectrum kernel B
  congr 2
  apply MeasureTheory.integral_congr_ae
  filter_upwards with t
  have h := scale_perron hx0 (show (0:ℝ) < 1 from zero_lt_one) ((line X:ℂ)+t*I)
  rw [mul_one] at h
  change _ * perron x x _ = _
  rw [h, mul_assoc]

theorem ramp_zero {t : ℝ} (ht : 2*x ≤ t) (hx : 0 ≤ x) : ramp x x t = 0 := by
  rw [ramp, max_eq_right (by linarith : x+x-t ≤ 0), max_eq_right (by linarith : x-t ≤ 0)]
  simp

theorem ramp_one {t : ℝ} (ht : t ≤ x) (hx : 0 < x) : ramp x x t = 1 := by
  rw [ramp, max_eq_left (by linarith : 0 ≤ x+x-t), max_eq_left (by linarith : 0 ≤ x-t),
    show x+x-t-(x-t) = x by ring]
  exact div_self (ofReal_ne_zero.mpr hx.ne')

theorem ramp_norm (x t : ℝ) (hx : 0 < x) : ‖ramp x x t‖ ≤ 1 := by
  rw [ramp, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos hx, div_le_iff₀ hx, one_mul, abs_le]
  rcases le_total t x with h|h
  · rw [max_eq_left (by linarith : 0 ≤ x+x-t), max_eq_left (by linarith : 0 ≤ x-t)]
    constructor <;> linarith
  · rw [max_eq_right (by linarith : x-t ≤ 0), sub_zero]
    exact ⟨le_trans (by linarith) (le_max_right _ _), max_le (by linarith) hx.le⟩

theorem ramp_bound (hg : PrimitiveGRH) (χ : DirichletCharacter ℂ q) (hX : 8 ≤ X)
    (hq : (q:ℝ) ≤ X) (hlo : X/2 ≤ x) (hhi : x ≤ X) :
    ‖(∑ n ∈ Finset.Ioc 0 ⌊2*X⌋₊, twist χ n * ramp x x n) -
      (if χ = 1 then (1:ℂ) else 0) * ((x + x/2 : ℝ) : ℂ)‖ ≤
      10^17 * Real.sqrt X * L X := by
  have hx : x ∈ Set.Icc (X/8) (2*X) := ⟨by linarith, by linarith⟩
  have hx0 : 0 < x := by linarith
  have hX0 : 0 < X := by linarith
  have he : (∑' n, twist χ n * ramp x x n) =
      ∑ n ∈ Finset.Ioc 0 ⌊2*X⌋₊, twist χ n * ramp x x n := by
    refine tsum_eq_sum fun n hn => ?_
    by_cases h : n = 0
    · simp [h, twist]
    have hh : 2*X < (n:ℝ) := (Nat.floor_lt (by positivity)).mp
      (lt_of_not_ge fun he => hn (Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero h,he⟩))
    rw [ramp_zero (by linarith) hx0.le, mul_zero]
  rw [← he, ramp_formula hg χ hX (by linarith), add_sub_cancel_left]
  refine (synth_difference hX (integrable_wide hg χ hX) hx (by linarith)).trans ?_
  have hpow : x^(line X) ≤ 15 * Real.sqrt X := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hX0.le]
    linarith [pow_cost hX hx]
  have hv := wide_variation_L1 hg hX hq χ
  have hl : 0 < L X := zero_lt_one.trans_le (one_L hX)
  have hc := variationCost_pos
  calc
    _ ≤ 48 * (24 * variationCost * L X) * (15 * Real.sqrt X) := by gcongr
    _ = (48 * 24 * variationCost * 15) * Real.sqrt X * L X := by ring
    _ ≤ _ := by
      have h := psiConstant_le
      unfold psiConstant prefixCost at h
      gcongr
      linarith

open Finset

def weight (X : ℝ) (n : ℕ) : ℂ := ramp X X n - ramp (X/2) (X/2) n

theorem weight_bound (hg : PrimitiveGRH) (χ : DirichletCharacter ℂ q) (hX : 8 ≤ X)
    (hq : (q:ℝ) ≤ X) :
    ‖(∑ n ∈ Ioc 0 ⌊2*X⌋₊, twist χ n * weight X n) -
      (if χ = 1 then (1:ℂ) else 0) * ((3*X/4 : ℝ) : ℂ)‖ ≤
      2 * 10^17 * Real.sqrt X * L X := by
  simp only [weight, mul_sub, sum_sub_distrib]
  rw [show 3*X/4 = (X + X/2) - (X/2 + X/2/2) by ring, ofReal_sub, mul_sub, sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans ((add_le_add (ramp_bound hg χ hX hq (by linarith) le_rfl)
    (ramp_bound hg χ hX hq le_rfl (by linarith))).trans_eq (by ring))

end
end GRHApplications.Smooth
