module

public import GRHPillars.ArGrid

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars
noncomputable section
open MeasureTheory Filter Ar
open scoped Classical

/-- A one-dimensional Sobolev estimate on the smallest admissible arc. -/
theorem energy_at_zero {P : ℝ → ℂ} (hd : ContDiff ℝ 1 P)
    {X C : ℝ} (hx : 0 < X) (h : (∫ t in -(1/X)..1/X, energy X P t) ≤ C) :
    ‖P 0‖^2 ≤ 2 * C * X := by
  let d := 1 / X
  have hδ : 0 < d := by unfold d; positivity
  have hc : Continuous P := hd.continuous
  have hd' : Continuous (deriv P) := hd.continuous_deriv le_rfl
  let f := fun t => 2 * inner ℝ (P t) (deriv P t)
  have hf : Continuous f := continuous_const.mul (hc.inner hd')
  have he : Continuous (energy X P) :=
    (hc.norm.pow 2).add ((hd'.div_const _).norm.pow 2)
  have hn : 0 ≤ᵐ[volume.restrict (Set.Ioc (-d) d)] energy X P :=
    Eventually.of_forall fun t => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hi (y : ℝ) (hy : y ∈ Set.Icc 0 d) :
      (∫ t in (0:ℝ)..y, energy X P t) ≤ C :=
    (intervalIntegral.integral_mono_interval (neg_nonpos.mpr hδ.le) hy.1 hy.2 hn
      (he.intervalIntegrable _ _)).trans h
  have hstep (t : ℝ) : -f t ≤ X * energy X P t := by
    have hb := abs_real_inner_le_norm (P t) (deriv P t)
    have hs := neg_le_abs (inner ℝ (P t) (deriv P t))
    unfold f energy
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
    have hh := mul_le_mul_of_nonneg_left (hs.trans hb) hx.le
    field_simp
    nlinarith only [hh, sq_nonneg (X * ‖P t‖ - ‖deriv P t‖)]
  have hh (y : ℝ) (hy : y ∈ Set.Icc 0 d) : ‖P 0‖^2 - X*C ≤ energy X P y := by
    have hi' := intervalIntegral.integral_mono_on (μ := volume) hy.1 (hf.neg.intervalIntegrable _ _)
      ((he.const_mul X).intervalIntegrable _ _) (fun t _ => hstep t)
    have hv : ∀ t ∈ Set.uIcc 0 y, HasDerivAt (fun z => ‖P z‖^2) (f t) t :=
      fun t _ => ((hd.differentiable one_ne_zero) t).hasDerivAt.norm_sq
    simp only [Pi.neg_apply, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hv (hf.intervalIntegrable _ _)] at hi'
    refine le_trans ?_ (le_add_of_nonneg_right (sq_nonneg ‖deriv P y / (X:ℂ)‖))
    linarith only [hi', mul_le_mul_of_nonneg_left (hi y hy) hx.le]
  have hb := (intervalIntegral.integral_mono_on hδ.le intervalIntegrable_const
    (he.intervalIntegrable _ _) hh).trans (hi d ⟨hδ.le, le_rfl⟩)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hb
  unfold d at hb
  field_simp at hb
  linarith

/-- An improved grid estimate would already improve the squared sharp
von Mangoldt discrepancy on each admissible interval at level one. -/
theorem grid_endpoint {X C : ℝ} (g : Grid X C) (hx : 8 ≤ X) (l r : ℕ)
    (hl : X/4 ≤ l) (hr : (r:ℝ) ≤ 2*X) :
    |∑ n ∈ Finset.Icc l r, (ArithmeticFunction.vonMangoldt n - 1)|^2 ≤ 2 * C * X := by
  have h : 0 < X := by linarith
  have hδ : 1/X ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hi := g l r 1 hl hr le_rfl (by norm_num; linarith) (1/X) le_rfl hδ
  rw [Finset.sum_range_one, Nat.cast_one, mul_one,
    mul_one_div, mul_div_cancel_right₀ _ h.ne'] at hi
  have hd : ContDiff ℝ 1 (gridSum l r 1 0) := by
    unfold gridSum phase
    have hc : ContDiff ℝ 1 ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
    simp only [Complex.ofReal_mul]
    fun_prop
  have hg := energy_at_zero hd h hi
  have hc : centre 1 0 = 1 := by simp [centre,phase]
  have hs : gridSum l r 1 0 0 =
      ((∑ n ∈ Finset.Icc l r, (ArithmeticFunction.vonMangoldt n - 1) : ℝ) : ℂ) := by
    simp [gridSum, hc, phase]
  rwa [hs, Complex.norm_real, Real.norm_eq_abs] at hg

end
end GRHPillars
