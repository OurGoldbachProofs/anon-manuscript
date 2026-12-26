module

public import GRHSynthesisV2.TernaryMap

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHSynthesisV2.Ternary
noncomputable section
open Complex Metric Set GRHPillars GRHPillars.Sharp GRHPillars.Contour
open scoped Topology
set_option maxHeartbeats 1600000


lemma charge_lower {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) :
    2 * (1-x) ≤ charge x * (1+x) := by
  let f := fun y : ℝ => Real.log y + 2*(1-y)/(1+y)
  have hd (y : ℝ) (hy : y ∈ Ioi (0:ℝ)) :
      HasDerivAt f ((1-y)^2/(y*(1+y)^2)) y := by
    change 0 < y at hy
    convert (Real.hasDerivAt_log hy.ne').add ((((hasDerivAt_id' y).const_sub 1).const_mul
      2).div ((hasDerivAt_id' y).const_add 1) (by positivity)) using 1
    field_simp; ring
  have hm : MonotoneOn f (Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi _) (fun y h => (hd y h).continuousAt.continuousWithinAt)
      (fun y h => (hd y (interior_subset h)).differentiableAt.differentiableWithinAt)
      (fun y h => by
        have hp : 0 < y := interior_subset h
        rw [(hd y hp).deriv]; positivity)
  have ht := hm hx (mem_Ioi.mpr zero_lt_one) hu
  simp only [f, Real.log_one, sub_self,mul_zero,zero_div,add_zero] at ht
  rw [charge, ← div_le_iff₀ (by positivity : 0 < 1+x)]
  linarith

lemma cost_near {r u : ℝ} (hp : 0 < r) (hr : r ≤ 505/1000) (hu : 0 < u) :
    cost r u ≤ (149/100 * charge r) / u := by
  have hc : 0 ≤ charge r := neg_nonneg.mpr (Real.log_nonpos hp.le (by linarith))
  rw [cost,mul_comm u, div_mul_eq_div_div, div_le_div_iff_of_pos_right hu]
  have h := mul_le_mul_of_nonneg_right (charge_lower hp (by linarith)) (show 0 ≤ 1+r by positivity)
  rw [div_le_iff₀ (by linarith)]
  have he : (1+r)^2 ≤ 2 * (149/100) * (1-r*(467/1000)) := by
    linarith only [hr,pow_le_pow_left₀ (by positivity : 0 ≤ 1+r)
      (by linarith : 1+r ≤ 1+505/1000) 2]
  linarith only [h,mul_le_mul_of_nonneg_left he hc]

lemma cost_far {r u : ℝ} (hr : 505/1000 ≤ r) (hu : r ≤ 9/10)
    (hv : r-467/1000 ≤ u) : cost r u ≤ 43 * charge r := by
  have hp : 0 < r := by linarith
  have hc : 0 ≤ charge r := neg_nonneg.mpr (Real.log_nonpos hp.le (by linarith))
  rw [cost, div_le_iff₀ (mul_pos (by linarith) (by linarith))]
  have h := mul_le_mul_of_nonneg_right (charge_lower hp (by linarith)) (show 0 ≤ 1+r by positivity)
  have he : (1+r)^2 ≤ 2 * 43 * (u*(1-r*(467/1000))) := by
    linarith only [hr,mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hu),
      mul_le_mul_of_nonneg_right hv (show 0 ≤ 1-r*(467/1000) by linarith)]
  linarith only [h,mul_le_mul_of_nonneg_left he hc]

def jac (a : ℝ) (s : ℂ) := 2/(k * ‖s-center a+2‖^2)

lemma jac_le {a : ℝ} {s : ℂ} (h : 59/40 ≤ ‖s-center a+2‖) : jac a s ≤ 1 := by
  have hh : 0 < ‖s-center a+2‖ := by linarith
  rw [jac,k,div_le_one (by positivity)]
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 59/40) h 2]


lemma shift_bound {a : ℝ} {ρ : ℂ} (hr : ‖ρ‖ ≤ 505/1000) (hp : (draw a ρ).re = 1/2) :
    ‖draw a ρ-center a+2‖ ≤ 8/5 := by
  let v := draw a ρ - center a + 2
  have hv : v.re = 59/40 := by norm_num [v,hp,center]
  have hv0 : v ≠ 0 := by intro h; rw [h,zero_re] at hv; norm_num at hv
  have hk : 0 < k := by norm_num [k]
  have he : ‖(v-2)/(k*v)‖ ≤ 505/1000 := by
    rw [show v-2 = draw a ρ - center a by unfold v; ring]
    exact (congrArg norm (coord_draw a (hr.trans (by norm_num)))).trans_le hr
  rw [norm_div,norm_mul,Complex.norm_of_nonneg hk.le,
    div_le_iff₀ (mul_pos hk (norm_pos_iff.mpr hv0))] at he
  have hh := pow_le_pow_left₀ (norm_nonneg _) he 2
  change ‖v‖ ≤ _
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num),Complex.sq_norm,normSq_apply,hv]
  rw [mul_pow,mul_pow,Complex.sq_norm,Complex.sq_norm,normSq_apply,normSq_apply,
    sub_re,sub_im,hv,re_ofNat,im_ofNat,k] at hh
  linarith only [hh]

lemma derivative_dist {a : ℝ} {s ρ : ℂ} (hu : 59/40 ≤ ‖s-center a+2‖)
    (hr : ‖ρ‖ ≤ 505/1000) (hp : (draw a ρ).re = 1/2) :
    jac a s * ‖s-draw a ρ‖ ≤ 109/100 * ‖coord a s - ρ‖ := by
  let v := draw a ρ-center a+2
  let u := s-center a+2
  have hv : 0 < ‖v‖ := by
    refine lt_of_lt_of_le ?_ (Complex.re_le_norm _)
    norm_num [v,center,hp]
  have hu' : 0 < ‖u‖ := by unfold u; linarith
  have hk : 0 < k := by norm_num [k]
  have he : (coord a s - ρ) * (k:ℂ) * u * v = 2 * (s - draw a ρ) := by
    conv_lhs => arg 1; arg 1; arg 1; arg 2; rw [← coord_draw a (hr.trans (by norm_num))]
    have hu0 := norm_pos_iff.mp hu'
    have hv0 := norm_pos_iff.mp hv
    have hk0 := ofReal_ne_zero.mpr hk.ne'
    change ((s-center a)/(k*u)-(draw a ρ-center a)/(k*v)) * (k:ℂ) * u * v = _
    field_simp
    unfold u v
    ring
  have he' := congrArg norm he
  simp only [norm_mul,Complex.norm_of_nonneg hk.le,Complex.norm_ofNat] at he'
  change 2 / (k * ‖u‖^2) * _ ≤ _
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity), ← he']
  have hl : ‖v‖ ≤ 109/100 * ‖u‖ := by
    unfold u v
    linarith only [hu,shift_bound hr hp]
  linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ ‖coord a s - ρ‖ * k * ‖u‖ by positivity)]

end
end GRHSynthesisV2.Ternary
