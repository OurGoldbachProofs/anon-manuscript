module

/- Ported from GRHClassical (Apache-2.0) with new module paths and namespace. -/

public import GRHPillars.OscEstimate
public import GRHPillars.Characters
public import GRHPillars.GridSpectrum
public import GRHPillars.GridTask

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars.Sharp
noncomputable section
open Complex Filter MeasureTheory Set Metric
open scoped Topology Classical

open Contour
variable {X Y x : ℝ} {q : ℕ} [NeZero q]

/-- Invert on the specific line used for the vertical difference estimate. -/
theorem sharp_error (hg : PrimitiveGRH) (hX : 8 ≤ X) (χ : DirichletCharacter ℂ q)
    (hx : x ∈ Icc (X/8) (2*X)) :
    ‖cumul (charCoeff χ) x - synth (line X) (spec X (B χ X)) x‖ ≤ 2 * L X := by
  have hx1 : 1 ≤ x := by linarith [hx.1]
  have hx0 : 0 < x := by linarith
  have hw := (width_ok hX).1
  have hu : x*width X ≤ 1 := by
    rw [width, ← div_eq_mul_inv, div_le_iff₀ (by linarith : 0 < 4*X)]
    linarith [hx.2]
  have hh := mul_pos hx0 hw
  apply smooth_residual χ hX hx1 hx.2 hh hu
  have hflag : (if χ = 1 then (1 : ℂ) else 0) = principalFlag χ := by
    by_cases hχ : χ = 1 <;> simp [principalFlag, hχ]
  have he (n : ℕ) : twist χ n = Perron.twistedCoefficient χ n := rfl
  simp_rw [ramp_eq, he, hflag]
  rw [Perron.smoothed_twist_eq_vertical χ hx0 hh,
    shift_line χ (all_of_primitive hg) explicit_log_control.1 explicit_log_control.2
      (line_mem hX).1 (line_mem hX).2 hx1 hh,
    smul_add, smul_smul, Perron.kernel_at_one hh]
  have hp : (1 / (2 * Real.pi)) * (2 * Real.pi) = 1 := by field_simp [Real.pi_pos.ne']
  rw [hp, one_smul, add_comm]
  unfold synth spec B
  congr 2
  apply integral_congr_ae
  filter_upwards with t
  change _ * perron x (x * width X) _ = _
  rw [scale_perron hx0 hw, mul_assoc]

def prefixCost := 2 + 48 * variationCost * 15

theorem prefixCost_ge : 1 ≤ prefixCost := by
  unfold prefixCost
  linarith [variationCost_pos]

theorem sharp_prefix (hg : PrimitiveGRH) : SharpPrefix prefixCost := by
  intro X Y hX hY q _ hq χ x hx hx'
  let A := spec X (B χ X)
  have hp := variationCost_pos
  have hx0 : 0 < x := by linarith
  have hX0 : 0 < X := by linarith
  have hpow : x^(line X) ≤ 15 * Real.sqrt X := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hX0.le]
    linarith [pow_cost hX hx]
  have hL := one_L (hX.trans hY)
  have hE : L X ≤ Real.sqrt X * L Y ^ 2 := by
    have : L X ≤ L Y := Real.log_le_log (by linarith) (by linarith : 3*X ≤ 3*Y)
    exact this.trans ((by nlinarith : L Y ≤ L Y^2).trans
      (le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_sqrt.mpr (by linarith))))
  refine (norm_le_norm_sub_add _ (synth (line X) A x)).trans ?_
  calc
    _ ≤ 2 * L X + 48 * (∫ t, ‖A t - A (t + gap X)‖) * x^(line X) :=
      add_le_add (sharp_error hg hX χ hx) (synth_difference hX (int_spec hg χ hX) hx hx')
    _ ≤ 2 * (Real.sqrt X * L Y ^ 2) + 48 * (variationCost * L Y ^ 2) * (15 * Real.sqrt X) := by
      have hv : (∫ t, ‖A t - A (t + gap X)‖) ≤ variationCost * L Y ^ 2 :=
        spec_variation hg hX hY hq χ
      gcongr
    _ = _ := by unfold prefixCost; ring

theorem variation_spectrum (hg : PrimitiveGRH) :
    VariationSpectrum pointConstant variationCost := by
  intro X hX q _ hq χ
  obtain ⟨hi,hm,ha⟩ := spectrum_estimates point_pos hX
    (cont_spec hX (cont_B hg χ hX)).aestronglyMeasurable
    (norm_spec point_pos hX hq (bound_B hg χ hX))
  exact ⟨spec X (B χ X),hi,hm,ha,fun _ hx => sharp_error hg hX χ hx,
    spec_variation hg hX le_rfl hq χ⟩

theorem sharpSpectrum (hg : PrimitiveGRH) : SharpSpectrum :=
  sharpSpectrum_of_variation point_pos variationCost_pos (variation_spectrum hg)

end
end GRHPillars.Sharp

namespace GRHPillars
open Sharp
open scoped Classical

noncomputable def psiConstant : ℝ := 100 * prefixCost

theorem psiConstant_pos : 0 < psiConstant := by
  unfold psiConstant
  linarith [prefixCost_ge]

theorem character_bound (hg : PrimitiveGRH) : CharacterBound psiConstant :=
  character_bound_of_prefix prefixCost_ge (sharp_prefix hg)

theorem psi_character (hg : PrimitiveGRH) (x : ℝ) (hx : 4 ≤ x)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) :
    ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) -
      (if χ = 1 then (1:ℂ) else 0) * (x:ℂ)‖ ≤
      psiConstant * Real.sqrt x * Real.log (3 * (q:ℝ) * x)^2 :=
  psi_character_of_prefix prefixCost_ge (sharp_prefix hg) x hx q χ

theorem grid_four (hg : PrimitiveGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 8 ≤ X → Grid X (C*Real.log (3*X)^4) :=
  grid_four_of_spectrum (sharpSpectrum hg)

theorem proved_GridTask : GridTask :=
  fun hg => grid_task_of_spectrum (sharpSpectrum hg)

end GRHPillars
