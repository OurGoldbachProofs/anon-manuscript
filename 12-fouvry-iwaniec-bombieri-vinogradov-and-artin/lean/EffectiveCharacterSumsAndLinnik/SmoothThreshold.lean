import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveCharacterSumsAndLinnik

noncomputable def smoothScale (x a : ℝ) : ℝ :=
  (Real.log x / Real.log ((Real.log x) ^ a)) / Real.sqrt ((Real.log x) ^ a)

theorem scale_formula {x : ℝ} (hx : 1 < x) (a : ℝ) :
    smoothScale x a = (Real.log x) ^ (1-a/2) / (a * Real.log (Real.log x)) := by
  have h := Real.log_pos hx
  rw [smoothScale, Real.log_rpow h, Real.sqrt_eq_rpow, ← Real.rpow_mul h.le,
    Real.rpow_sub h, Real.rpow_one, mul_one_div, div_right_comm]

theorem subcritical {a : ℝ} (h : 1 < a) (ha : a < 2) :
    Filter.Tendsto (fun x => smoothScale x a) Filter.atTop Filter.atTop := by
  have hp : 0 < a := by linarith
  have t : Filter.Tendsto (fun x : ℝ => a * (Real.log x / x ^ (1-a/2)))
      Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using ((isLittleO_log_rpow_atTop (show 0 < 1-a/2 by linarith)).tendsto_div_nhds_zero.const_mul a)
    · filter_upwards [Filter.eventually_gt_atTop (1:ℝ)] with x hx
      exact mul_pos hp (div_pos (Real.log_pos hx) (Real.rpow_pos_of_pos (by linarith) _))
  apply (t.inv_tendsto_nhdsGT_zero.comp Real.tendsto_log_atTop).congr'
  filter_upwards [Filter.eventually_gt_atTop (1:ℝ)] with x hx
  rw [scale_formula hx]
  simp only [Function.comp_apply, Pi.inv_apply, ← mul_div_assoc, inv_div]

theorem supercritical {a : ℝ} (h : 2 < a) :
    Filter.Tendsto (fun x => smoothScale x a) Filter.atTop (nhds 0) := by
  have p : 0 < a/2-1 := by linarith
  have u := (tendsto_rpow_neg_atTop p).comp Real.tendsto_log_atTop
  have v := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).const_mul_atTop
    (show 0 < a by linarith)
  apply (u.div_atTop v).congr'
  filter_upwards [Filter.eventually_gt_atTop (1:ℝ)] with x hx
  rw [scale_formula hx, neg_sub]
  rfl

theorem at_boundary : Filter.Tendsto (fun x => smoothScale x 2) Filter.atTop (nhds 0) := by
  have h := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).const_mul_atTop
    (show (0:ℝ)<2 by norm_num)
  apply ((tendsto_const_nhds (x := (1:ℝ))).div_atTop h).congr'
  filter_upwards [Filter.eventually_gt_atTop (1:ℝ)] with x hx
  rw [scale_formula hx, show (1:ℝ)-2/2 = 0 by norm_num, Real.rpow_zero]
  rfl

theorem stars_bars_exponent {L a : ℝ} (h : 1 < L) (ha : 1 < a) :
    (L / (a * Real.log L)) * Real.log (L^a / L) = (1-1/a)*L := by
  have hp : 0 < L := by linarith
  have hl := Real.log_pos h
  have hq : 0 < a := by linarith
  rw [Real.log_div (Real.rpow_pos_of_pos hp _).ne' hp.ne', Real.log_rpow hp]
  field_simp

end EffectiveCharacterSumsAndLinnik
