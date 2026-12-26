module

/- Refines GRHPillars.Spectrum, SharpSum and GRHDeep.BinarySpectrum (Apache-2.0).
   The analytic remainder of the local disk estimate is charged only once.
   Taking absolute spectral mass at each edge costs one extra logarithm. -/
public import GRHDeep.BinarySpectrum

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeepExt.Ternary
noncomputable section
open GRHPillars GRHPillars.Sharp GRHPillars.Contour MeasureTheory Set
open scoped Classical

variable {X : ℝ} {q : ℕ} [NeZero q]

theorem disk_bound (hg : PrimitiveGRH) (χ : DirichletCharacter ℂ q)
    (hX : 8 ≤ X) (hL : 150 ≤ L X) (t : ℝ) :
    ‖B χ X t‖ ≤ 7000 * L X * logHeight q t := by
  obtain ⟨Z,m,hZ,hcount,happrox⟩ := Osc.disk (all_of_primitive hg) χ t
  let z := Osc.point (gap X) t
  have hl : 0 < L X := by linarith
  have hc : Osc.countConstant ≤ 156 := by
    have hlog := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 12/11)
    norm_num at hlog
    rw [Osc.countConstant, div_le_iff₀ (by linarith)]
    linarith
  have ht := logHeight_ge_one q t
  have he := happrox (gap X) t (gap_pos hX) (gap_eighth hX) (by norm_num)
  have hP : ‖∑ ρ ∈ Z, (m ρ : ℂ) / (z - ρ)‖ ≤ 156 * logHeight q t * (4 * L X) := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (b := ∑ ρ ∈ Z, (m ρ : ℝ) * (4 * L X)) ?_ ?_
    · refine Finset.sum_le_sum fun ρ hρ => ?_
      have hden : gap X ≤ ‖z-ρ‖ := by
        refine le_trans ?_ (Complex.re_le_norm _)
        simp [z,Osc.point,hZ ρ hρ]
      rw [norm_div,Complex.norm_natCast]
      refine (div_le_div_of_nonneg_left (by positivity) (gap_pos hX) hden).trans_eq ?_
      rw [gap,div_inv_eq_mul]
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hcount.trans (mul_le_mul_of_nonneg_right hc
      (by linarith))) (by positivity)
  change ‖contourLog χ z‖ ≤ _
  refine le_trans (b := ‖contourLog χ z + ∑ ρ ∈ Z, (m ρ : ℂ) / (z - ρ)‖ +
    ‖∑ ρ ∈ Z, (m ρ : ℂ) / (z - ρ)‖) ?_ ?_
  · simpa only [add_sub_cancel_right] using
      norm_sub_le (contourLog χ z + ∑ ρ ∈ Z, (m ρ : ℂ) / (z - ρ))
        (∑ ρ ∈ Z, (m ρ : ℂ) / (z - ρ))
  refine (add_le_add he hP).trans ?_
  unfold Osc.errorConstant
  linarith only [ht,mul_le_mul_of_nonneg_right hL (show 0 ≤ logHeight q t by linarith)]

theorem height (hX : 8 ≤ X) (hL : 150 ≤ L X) (hq : (q:ℝ) ≤ X) (t : ℝ) :
    logHeight q t ≤ (27/10) * L X * (1 + |t|)^(gap X) := by
  let u := 1 + |t|
  have hu : 0 < u := by unfold u; positivity
  have hx : 0 < X := by linarith
  have hd := gap_pos hX
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_neZero q
  have hm : 2 * (q:ℝ) * (2 + |t|) ≤ (2 * (3*X)) * u := by
    calc
      _ ≤ 2 * X * (2 * (1 + |t|)) := by gcongr; linarith [abs_nonneg t]
      _ ≤ _ := by unfold u; rw [← mul_assoc]; gcongr ?_ * _; linarith
  have hs : Real.log (5/2) ≤ 1 := (Real.log_le_iff_le_exp (by norm_num)).mpr
    (by linarith [Real.exp_one_gt_d9])
  have ht := Real.log_le_sub_one_of_pos (show 0 < u^(gap X)/(5/2) by positivity)
  rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hu] at ht
  have hb : Real.log u ≤ (8/5)*L X*u^(gap X) := by
    have ha : gap X * Real.log u ≤ u^(gap X)/(5/2) := by linarith
    rw [gap,inv_mul_le_iff₀ (by positivity)] at ha
    unfold gap; linarith only [ha]
  have hp := Real.one_le_rpow (show 1 ≤ u from le_add_of_nonneg_right (abs_nonneg _)) hd.le
  refine (Real.log_le_log (by positivity) hm).trans ?_
  rw [Real.log_mul (by positivity) hu.ne', Real.log_mul (by norm_num) (by positivity)]
  change Real.log 2 + L X + Real.log u ≤ 27/10 * L X * u^(gap X)
  linarith only [hb, Real.log_two_lt_d9, hL, le_mul_of_one_le_right (by linarith : 0 ≤ L X) hp]

theorem ramp (hX : 8 ≤ X) (hL : 150 ≤ L X) (t : ℝ) :
    ‖K X t‖ * (1+|t|) * (1+|t|)^(2*gap X) ≤ 12 := by
  let u := 1 + |t|
  have hu : 0 < u := by unfold u; positivity
  have hx : 0 < X := by linarith
  have hc : (30*X)^(2*gap X) ≤ 2 := by
    rw [Real.rpow_def_of_pos (by positivity),
      show 30*X = 10 * (3*X) by ring, Real.log_mul (by norm_num) (by positivity),
      ← Real.le_log_iff_exp_le (by norm_num)]
    change (Real.log 10 + L X) * (2 * gap X) ≤ Real.log 2
    unfold gap
    field_simp
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10), hL,
      mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le (by positivity : 0 ≤ L X)]
  obtain ⟨ha,hb⟩ := ramp_bounds hX t
  change ‖K X t‖ * u ≤ 6 at ha
  change ‖K X t‖ * u * u ≤ 180*X at hb
  change ‖K X t‖ * u * u^(2*gap X) ≤ _
  by_cases h : u ≤ 30*X
  · have hpow := (Real.rpow_le_rpow hu.le h (by linarith [gap_pos hX] : 0 ≤ 2*gap X)).trans hc
    exact (mul_le_mul ha hpow (by positivity) (by norm_num)).trans (by norm_num)
  have hv : 1 ≤ u/(30*X) := (one_le_div (by positivity)).mpr (le_of_not_ge h)
  have hpow : u^(2*gap X) ≤ 2 * (u/(30*X)) := by
    calc
      _ = (30*X)^(2*gap X) * (u/(30*X))^(2*gap X) := by
        rw [← Real.mul_rpow (by positivity) (by positivity), mul_div_cancel₀ _ (by positivity)]
      _ ≤ _ := by
        refine mul_le_mul hc ?_ (by positivity) (by norm_num)
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hv (by linarith [gap_le hX] : 2*gap X ≤ 1)
  refine (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ ‖K X t‖ * u)).trans ?_
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith only [hb]

theorem spectrum_bound (hg : PrimitiveGRH) (χ : DirichletCharacter ℂ q)
    (hX : 8 ≤ X) (hL : 150 ≤ L X) (hq : (q:ℝ) ≤ X) (t : ℝ) :
    ‖spec X (B χ X) t‖ ≤ amplitude (23/10) X * tailWeight (gap X) t := by
  let u := 1 + |t|
  have hu : 0 < u := by unfold u; positivity
  have hb := (disk_bound hg χ hX hL t).trans
    (mul_le_mul_of_nonneg_left (height hX hL hq t) (by positivity))
  rw [spec, norm_mul, tailWeight, show -1-gap X = -(1+gap X) by ring,
    Real.rpow_neg hu.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  change ‖B χ X t‖ * ‖K X t‖ * u^(1+gap X) ≤ _
  calc
    _ ≤ 7000 * L X * (27/10 * L X * u^(gap X)) * ‖K X t‖ * u^(1+gap X) := by gcongr
    _ = 18900 * L X^2 * (‖K X t‖ * u * u^(2*gap X)) := by
      rw [Real.rpow_add hu, Real.rpow_one, two_mul, Real.rpow_add hu]; ring
    _ ≤ 18900 * L X^2 * 12 := mul_le_mul_of_nonneg_left (ramp hX hL t) (by positivity)
    _ ≤ _ := by unfold amplitude; linarith only [sq_nonneg (L X)]

theorem edge_synthesis {A : ℝ → ℂ} (hX : 8 ≤ X) {x : ℝ}
    (hx : x ∈ Icc (X/8) (2*X)) :
    ‖synth (line X) A x‖^2 ≤ (∫ t, ‖A t‖)^2 * X / 6 := by
  have hx0 : 0 < x := by linarith [hx.1]
  have hxp : 0 < X := by linarith
  have hπ : ‖(1/(2 * Real.pi) : ℝ)‖ ≤ 1/6 := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [Real.pi_gt_three]
  have hs : ‖synth (line X) A x‖ ≤ (1/6) * ((∫ t, ‖A t‖) * x^(line X)) := by
    rw [synth, norm_smul]
    refine mul_le_mul hπ ((norm_integral_le_integral_norm _).trans_eq ?_) (norm_nonneg _) (by norm_num)
    rw [← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun t => ?_))
    simp [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  have hx' : (x^(line X))^2 ≤ 6*X := by
    have hc : 0 ≤ 2*line X := by linarith [(line_mem hX).1]
    rw [← Real.rpow_mul_natCast hx0.le, Nat.cast_ofNat, mul_comm]
    calc
      _ ≤ (2*X)^(2*line X) := Real.rpow_le_rpow hx0.le hx.2 hc
      _ = (2*X) * (2*X)^(2*gap X) := by
        rw [show 2*line X = 1 + 2*gap X by unfold line; ring, Real.rpow_add (by positivity),
          Real.rpow_one]
      _ ≤ (2*X)*3 := by
        gcongr
        exact (Real.rpow_le_rpow (by positivity : 0 ≤ 2*X) (by linarith : 2*X ≤ 3*X)
          (by linarith [gap_pos hX])).trans (shift_cost hX)
      _ = _ := by ring
  refine (pow_le_pow_left₀ (norm_nonneg _) hs 2).trans ?_
  rw [mul_pow,mul_pow]
  linarith only [mul_le_mul_of_nonneg_left hx' (sq_nonneg (∫ t, ‖A t‖))]

end
end GRHDeepExt.Ternary
