module

/- Adapted from GRHPillars.OscEstimate and SharpPerron (Apache-2.0).
   The contour width depends only on X throughout. -/
public import GRHDeep.LogLBlocks

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeepExt.Ihara
noncomputable section
open GRHPillars GRHPillars.Sharp GRHPillars.Contour GRHDeep
open MeasureTheory Set
open scoped Classical

variable {X Y : ℝ} {q : ℕ} [NeZero q]

/-- Integrating the local estimate costs log(3X), independent of q. -/
theorem mixed_variation (hg : PrimitiveGRH) (hX : 8 ≤ X) (hY : X ≤ Y)
    (hq : (q:ℝ) ≤ Y) (χ : DirichletCharacter ℂ q) :
    (∫ t : ℝ, ‖spec X (B χ X) t - spec X (B χ X) (t+gap X)‖) ≤
      variationCost * L Y * L X := by
  let A := spec X (B χ X)
  have hc : Continuous A := cont_spec hX (cont_B hg χ hX)
  have hi : Integrable A := int_spec hg χ hX
  have hm := localCost_pos
  have hy : 0 < L Y := zero_lt_one.trans_le (one_L (hX.trans hY))
  have hc' : Continuous (fun t => ‖A t - A (t+gap X)‖) :=
    (hc.sub (hc.comp (continuous_id.add continuous_const))).norm
  refine (weighted_variation (A := localCost * (13 * L Y)) hX (by positivity) _
    hc' (fun _ => norm_nonneg _) (hi.sub (hi.comp_add_right (gap X))).norm ?_).trans ?_
  · intro a
    exact (spec_local hg χ hX a).trans
      ((mul_le_mul_of_nonneg_left (env_height hX hY hq a) hm.le).trans_eq (by ring))
  · unfold variationCost
    exact le_of_eq (by ring)

/-- One conductor logarithm and one length logarithm. -/
theorem psi_mixed (hg : PrimitiveGRH) (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hX : 8 ≤ X) :
    ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, χ n * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤
      10^15 * Real.sqrt X * Real.log (3 * (q:ℝ) * X) * Real.log (3*X) := by
  let Y := (q:ℝ) * X
  let A := spec X (B χ X)
  have hq : (1:ℝ) ≤ q := by exact_mod_cast Nat.pos_of_neZero q
  have hX0 : 0 < X := by linarith
  have hY : X ≤ Y := le_mul_of_one_le_left hX0.le hq
  have hqY : (q:ℝ) ≤ Y := le_mul_of_one_le_right (by positivity) (by linarith)
  have hx : X ∈ Icc (X/8) (2*X) := ⟨by linarith,by linarith⟩
  have hpow : X^(line X) ≤ 15 * Real.sqrt X := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hX0.le]
    linarith [pow_cost hX hx]
  have hl := one_L hX
  have hL := one_L (hX.trans hY)
  have hE : L X ≤ Real.sqrt X * L Y * L X :=
    le_mul_of_one_le_left (by linarith) (one_le_mul_of_one_le_of_one_le
      (Real.one_le_sqrt.mpr (by linarith)) hL)
  have hb : ‖cumul (charCoeff χ) X‖ ≤ 10^15 * Real.sqrt X * L Y * L X := by
    have := variationCost_pos
    have hv := mixed_variation hg hX hY hqY χ
    have hp : prefixCost ≤ 10^15 := by
      have := psiConstant_le
      unfold psiConstant at this
      linarith
    refine (norm_le_norm_sub_add _ (synth (line X) A X)).trans ?_
    calc
      _ ≤ 2 * L X + 48 * (∫ t, ‖A t - A (t + gap X)‖) * X^(line X) :=
        add_le_add (sharp_error hg hX χ hx) (synth_difference hX (int_spec hg χ hX) hx (by linarith))
      _ ≤ 2 * (Real.sqrt X * L Y * L X) +
          48 * (variationCost * L Y * L X) * (15 * Real.sqrt X) := by gcongr
      _ = prefixCost * Real.sqrt X * L Y * L X := by unfold prefixCost; ring
      _ ≤ _ := by gcongr
  rw [cumul_eq, separate_zero, show twist χ 0 = 0 by simp [twist], zero_add,
    ite_eq_right hχ, zero_mul, sub_zero, L, L, show 3 * Y = 3 * (q:ℝ) * X by unfold Y; ring] at hb
  exact hb

end
end GRHDeepExt.Ihara
