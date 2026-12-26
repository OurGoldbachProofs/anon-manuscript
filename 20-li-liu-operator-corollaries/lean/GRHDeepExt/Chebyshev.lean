module

/- The contour is that of GRHPillars.SharpPerron (Apache-2.0).
   Evaluate it at its own scale. The cost estimate adapts GRHPillars.PrimeEstimates. -/
public import GRHDeep.SelbergVariance
public import GRHPillars.PrimeEstimates

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeepExt
noncomputable section
open GRHPillars Sharp Contour GRHDeep Chebyshev Real
open scoped Classical

namespace UnitModulus

lemma power {x : ℝ} (hx : 8 ≤ x) : x ^ line x ≤ √x * (4/3) := by
  have hp : 0 < x := by linarith
  have hl := one_L hx
  have he : 1/4 ≤ log (4/3) := by
    have h := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 4/3)
    norm_num at h
    linarith
  rw [line, rpow_add hp, ← sqrt_eq_rpow]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  rw [rpow_def_of_pos hp, ← le_log_iff_exp_le (by norm_num),gap,← div_eq_mul_inv]
  apply le_trans _ he
  rw [div_le_iff₀ (by positivity)]
  have h : log x ≤ L x := log_le_log hp (by linarith : x ≤ 3*x)
  linarith

lemma variation_le : variationCost ≤ 12 * 10^11 := by
  have h : (1:ℝ)/12 ≤ Real.log (12/11) := by
    have h' := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 12/11)
    norm_num at h'
    linarith
  have h0 : 0 < Real.log (12/11) := by linarith
  have hr : (Real.log (12/11))⁻¹ ≤ 12 := by
    rw [← one_div,div_le_iff₀ h0]
    linarith
  have hp : pointConstant ≤ 1000000 := by
    unfold pointConstant logControlConstant
    linarith
  have hv : variationConstant ≤ 500000 := by
    have hc : Osc.countConstant ≤ 156 := by
      rw [Osc.countConstant,div_le_iff₀ h0]
      linarith
    have hm := mul_le_mul hc (show 2 * Real.pi ≤ 8 by linarith [Real.pi_lt_four])
      (by positivity) (by norm_num)
    unfold variationConstant Osc.errorConstant
    linarith
  unfold variationCost localCost
  linarith

lemma sharp (hg : PrimitiveGRH) {x : ℝ} (hx : 8 ≤ x) :
    |psi x - (⌊x⌋₊+1)| ≤ 2 * L x + 768 * 10^11 * √x * L x ^ 2 := by
  let χ : DirichletCharacter ℂ 1 := 1
  let A := spec x (B χ x)
  have hx' : x ∈ Set.Icc (x/8) (2*x) := ⟨by linarith, by linarith⟩
  have he := sharp_error hg hx χ hx'
  have hs := synth_difference hx (int_spec hg χ hx) hx' (by linarith)
  have hv : (∫ t, ‖A t - A (t + gap x)‖) ≤ 12 * 10^11 * L x ^ 2 :=
    (spec_variation hg hx le_rfl (by push_cast; linarith : ((1:ℕ):ℝ) ≤ x) χ).trans
      (mul_le_mul_of_nonneg_right variation_le (sq_nonneg _))
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← Local.unit_cumul]
  refine (norm_le_norm_sub_add _ (synth (line x) A x)).trans
    ((add_le_add he hs).trans ?_)
  calc
    _ ≤ 2 * L x + 48 * (12 * 10^11 * L x^2) * (√x * (4/3)) := by gcongr; exact power hx
    _ = _ := by ring

end UnitModulus

theorem psi_one (hg : PrimitiveGRH) (x : ℝ) (hx : 2 ≤ x) :
    |psi x - x| ≤ (768 * 10^11 + 3) * √x * log (3*x)^2 := by
  have hl := one_le_log (by linarith : 4 ≤ 3*x)
  have hr := one_le_sqrt.mpr (by linarith : 1 ≤ x)
  have hb := one_le_mul_of_one_le_of_one_le hr (one_le_pow₀ hl (n := 2))
  rcases le_or_gt 8 x with h|h
  · have he := UnitModulus.sharp hg h
    unfold L at he
    have hw : log (3*x) ≤ √x * log (3*x)^2 :=
      (le_self_pow₀ hl (by decide)).trans (le_mul_of_one_le_left (sq_nonneg _) hr)
    exact abs_le.mpr (by
      constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2,hw,hb,
        Nat.floor_le (by linarith : 0 ≤ x),Nat.lt_floor_add_one x])
  have hu : psi x ≤ 6*x := by
    refine (psi_le_const_mul_self (by linarith)).trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
    push_cast
    linarith [log_two_lt_d9]
  exact abs_le.mpr (by constructor <;> linarith [psi_nonneg x])

theorem theta_one (hg : PrimitiveGRH) (x : ℝ) (hx : 2 ≤ x) :
    |theta x - x| ≤ (768 * 10^11 + 5) * √x * log (3*x)^2 := by
  have he := psi_one hg x hx
  have hl := one_le_log (by linarith : 4 ≤ 3*x)
  have hw : log x ≤ log (3*x)^2 :=
    (log_le_log (by linarith) (by linarith : x ≤ 3*x)).trans (le_self_pow₀ hl (by decide))
  have hp := (psi_sub_theta_le (by linarith : 1 ≤ x)).trans
    (mul_le_mul_of_nonneg_left hw (by positivity))
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2,
    theta_le_psi x,hp,show 0 ≤ √x * log (3*x)^2 by positivity]

end
end GRHDeepExt
