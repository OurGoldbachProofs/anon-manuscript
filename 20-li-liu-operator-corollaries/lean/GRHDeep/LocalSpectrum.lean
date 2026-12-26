module

/- Local averaging of the vertical difference. The translation and Fubini
arguments adapt OscTranslate and OscWeight in GRHPillars (Apache-2.0). -/
public import GRHPillars.PrimeEstimates

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeep
noncomputable section
open GRHPillars MeasureTheory Set Filter
open scoped Classical

namespace Local
open Sharp Complex
variable {X x y c : ℝ} {A : ℝ → ℂ}

def wave (t z : ℝ) := exp (↑(t*z) * I)
def band := Icc (-1/8 : ℝ) (1/8)
def average (X : ℝ) (A : ℝ → ℂ) (a : ℝ) :=
  ∫ u in band, wave u (Real.log X) * A (a+u)
def weight (X x : ℝ) :=
  ∫ u in band, wave u (Real.log X - Real.log x)
def delta (X : ℝ) (A : ℝ → ℂ) (t : ℝ) := A t - A (t+gap X)
def factor (X x : ℝ) := weight X x * (1 - wave (-gap X) (Real.log x))

lemma mass : volume.real band = 1/4 := by
  rw [band, Real.volume_real_Icc]; norm_num

lemma unit_wave (t z : ℝ) : ‖wave t z‖ = 1 := norm_exp_ofReal_mul_I _

lemma wave_add (t a b : ℝ) : wave t (a+b) = wave t a * wave t b := by
  simp only [wave, mul_add, ofReal_add, add_mul, exp_add]

lemma wave_sub (t a b : ℝ) : wave t (a-b) = wave t a * wave (-t) b := by
  rw [sub_eq_add_neg, wave_add]
  simp [wave]

lemma wave_pow (hx : 0 < x) (t : ℝ) : wave t (Real.log x) = (x:ℂ)^((t:ℂ)*I) := by
  rw [wave, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), ofReal_mul, ofReal_log hx.le]
  ring_nf

lemma wave_dist (t a b : ℝ) : ‖wave t a - wave t b‖ ≤ 2 * |t| * |a-b| := by
  rw [show wave t a - wave t b = (wave t (a-b) - 1) * wave t b by
    rw [sub_mul, one_mul, ← wave_add, sub_add_cancel], norm_mul, unit_wave, mul_one]
  have he : ‖(↑(t*(a-b)):ℂ) * I‖ = |t| * |a-b| := by
    rw [norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_mul]
  by_cases h : ‖(↑(t*(a-b)):ℂ) * I‖ ≤ 1
  · exact (norm_exp_sub_one_le h).trans_eq (by rw [he, mul_assoc])
  · refine (norm_sub_le _ _).trans ?_
    rw [unit_wave,norm_one]
    linarith only [he, h]

lemma average_prod (hc : Continuous A) (hi : Integrable A) (X : ℝ) :
    Integrable (Function.uncurry (fun u a => wave u (Real.log X) * A (a+u)))
      ((volume.restrict band).prod volume) := by
  have h : Continuous (fun p : ℝ × ℝ => wave p.1 (Real.log X) * A (p.2+p.1)) := by
    unfold wave
    fun_prop
  refine (integrable_prod_iff h.aestronglyMeasurable).mpr
    ⟨ae_of_all _ (fun u => (hi.comp_add_right u).const_mul (wave u (Real.log X))), ?_⟩
  simp only [norm_mul, unit_wave, one_mul, integral_add_right_eq_self (fun a => ‖A a‖)]
  unfold band
  exact integrable_const _

lemma average_int (hc : Continuous A) (hi : Integrable A) (X : ℝ) :
    Integrable (average X A) := (average_prod hc hi X).integral_prod_right

lemma shift_synth (hi : Integrable A) (hx : 0 < x) (c u : ℝ) :
    synth c (fun t => A (t+u)) x = wave (-u) (Real.log x) * synth c A x := by
  have hs := synth_translate u c hi hx
  rw [← Me.synth_sub _ hi (hi.comp_add_right u) hx, ← wave_pow hx] at hs
  have h : wave u (Real.log x) * synth c (fun t => A (t+u)) x = synth c A x := by
    linear_combination hs
  rw [← h, ← mul_assoc, show wave (-u) (Real.log x) * wave u (Real.log x) = 1 by
    simp [wave, ← exp_add], one_mul]

lemma average_synth (hc : Continuous A) (hi : Integrable A) (hx : 0 < x) (X c : ℝ) :
    synth c (average X A) x = weight X x * synth c A x := by
  let P (t : ℝ) := (x:ℂ)^((c:ℂ) + t*I)
  let F (u a : ℝ) := wave u (Real.log X) * A (a+u) * P a
  have hF : Integrable (Function.uncurry F) ((volume.restrict band).prod volume) := by
    refine ((average_prod hc hi X).norm.mul_const (x^c)).mono' ?_ ?_
    · have hP : Continuous (fun p : ℝ × ℝ => P p.2) := by
        have hn := ofReal_ne_zero.mpr hx.ne'
        unfold P
        fun_prop
      exact ((average_prod hc hi X).aestronglyMeasurable.mul hP.aestronglyMeasurable)
    · filter_upwards with p
      simp [Function.uncurry,F,P,norm_cpow_eq_rpow_re_of_pos hx]
  have he (u : ℝ) : (1/(2*Real.pi)) • (∫ a, F u a) =
      wave u (Real.log X - Real.log x) * synth c A x := by
    unfold F
    simp_rw [mul_assoc (wave _ _)]
    rw [integral_const_mul, ← mul_smul_comm, wave_sub, mul_assoc, ← shift_synth hi hx]
    rfl
  change (1/(2*Real.pi)) • (∫ t, average X A t * P t) = _
  simp only [average, ← integral_mul_const]
  change (1/(2*Real.pi)) • (∫ t, ∫ u in band, F u t) = _
  rw [← integral_integral_swap hF, ← integral_smul]
  simp only [he, integral_mul_const, weight]

lemma delta_int (hi : Integrable A) (X : ℝ) : Integrable (delta X A) :=
  hi.sub (hi.comp_add_right (gap X))

lemma localize (hc : Continuous A) (hi : Integrable A) (hx : 0 < x) (X c : ℝ) :
    synth c (average X (delta X A)) x = factor X x * synth c A x := by
  have hd : Continuous (delta X A) := hc.sub (hc.comp (continuous_id.add continuous_const))
  rw [average_synth hd (delta_int hi X) hx, factor]
  change weight X x * synth c (A - fun t => A (t+gap X)) x = _
  rw [← Me.synth_sub _ hi (hi.comp_add_right _) hx, shift_synth hi hx]
  ring

lemma local_mass (A : ℝ → ℂ) (X a : ℝ) :
    ‖average X A a‖ ≤ ∫ t in Icc (a-1/8) (a+1/8), ‖A t‖ := by
  unfold average
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_mul, unit_wave, one_mul, band]
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1/8:ℝ) ≤ 1/8),
      intervalIntegral.integral_comp_add_left (fun t => ‖A t‖),
      intervalIntegral.integral_of_le (by linarith), sub_eq_add_neg, neg_div]

/-- Local pole variation saves a full logarithm in the amplitude. -/
theorem localized_bound (hg : PrimitiveGRH) (hX : 8 ≤ X) {q : ℕ} [NeZero q]
    (hq : (q:ℝ) ≤ X) (χ : DirichletCharacter ℂ q) (a : ℝ) :
    ‖average X (delta X (spec X (B χ X))) a‖ ≤ (10^11 * L X) / (1+|a|) := by
  have hp := localCost_pos
  have hl := zero_lt_one.trans_le (one_L hX)
  have hk : 13 * localCost ≤ 10^11 := by
    have hc := psiConstant_le
    unfold psiConstant prefixCost variationCost at hc
    linarith only [hc]
  have ht : tailWeight (gap X) a ≤ (1+|a|)⁻¹ := by
    rw [tailWeight, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by simp) (by linarith [gap_pos hX])
  refine (local_mass _ _ _).trans ((spec_local hg χ hX a).trans ?_)
  calc
    _ ≤ localCost * (13 * L X * tailWeight (gap X) a) :=
      mul_le_mul_of_nonneg_left (env_height hX le_rfl hq a) hp.le
    _ = (13 * localCost) * L X * tailWeight (gap X) a := by ring
    _ ≤ _ := by
      rw [div_eq_mul_inv]
      have : 0 < tailWeight (gap X) a := by unfold tailWeight; positivity
      gcongr

end Local
end
end GRHDeep
