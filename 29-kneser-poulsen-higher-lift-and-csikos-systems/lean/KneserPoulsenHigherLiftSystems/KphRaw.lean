import KneserPoulsenHigherLiftSystems.KphWallIntegral

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace KneserPoulsenHigherLiftSystems

namespace Nine

def ramp (u : ℝ) := max u 0

theorem legal {e : ℝ} (he : Side e) (i : Fin 9) : 245 < weights e i := by
  rcases he with rfl | rfl <;> fin_cases i <;> norm_num [weights]

theorem below {e : ℝ} (he : Side e) :
    0 < MeasureTheory.volume (core e ∩ room ⁻¹' Set.Iio 245) := by
  apply (((room_cont he).mono (core_subset e)).isOpen_inter_preimage
    (core_open e) isOpen_Iio).measure_pos MeasureTheory.volume
  refine ⟨![1/2-e/60000,-e/80,18*e/80,29*e/80,40*e/80,50*e/80],?_,?_⟩
  · intro i
    rw [gap_eq_slack]
    rcases he with rfl | rfl <;> fin_cases i <;> norm_num [slack]
  · rw [Set.mem_preimage,Set.mem_Iio]
    rcases he with rfl | rfl <;> norm_num [room,cost]

theorem full_integrable {e : ℝ} (he : Side e) {f : ℝ → ℝ} (hf : Continuous f) (s : ℝ) :
    MeasureTheory.IntegrableOn (fun x => jac x * f (room x+s)) (region e)
      MeasureTheory.volume :=
  ContinuousOn.integrableOn_compact (compact_region he)
    ((jac_cont he).mul (hf.comp_continuousOn ((room_cont he).add continuousOn_const)))

theorem ramp_late {e s : ℝ} (he : Side e) (hs : -175 ≤ s) :
    sweep e ramp s = sweep e id s := by
  apply MeasureTheory.setIntegral_congr_fun (closed_region e).measurableSet
  intro x hx
  simp only [ramp,id_eq,max_eq_left (by linarith only [room_bound he hx,hs] : 0 ≤ room x+s)]

theorem ramp_early {e : ℝ} (he : Side e) :
    sweep e id (-245) < sweep e ramp (-245) := by
  apply sub_pos.mp
  unfold sweep
  rw [← MeasureTheory.integral_sub (full_integrable he
    (show Continuous ramp by unfold ramp; fun_prop) _) (full_integrable he continuous_id _)]
  apply (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae _
    ((full_integrable he (show Continuous ramp by unfold ramp; fun_prop) (-245)).sub
      (full_integrable he continuous_id (-245)))).mpr
  · apply lt_of_lt_of_le (below he)
    apply MeasureTheory.measure_mono
    intro x hx
    refine ⟨?_,core_subset _ hx.1⟩
    have hl : room x < 245 := hx.2
    have hh : room x + -245 < 0 := by linarith
    exact (sub_pos.mpr (mul_lt_mul_of_pos_left (hh.trans_le (le_max_right _ _))
      (jac_pos he (core_subset e hx.1)))).ne'
  · exact (MeasureTheory.ae_restrict_iff' (closed_region e).measurableSet).mpr
      (MeasureTheory.ae_of_all _ fun x hx => sub_nonneg.mpr
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (jac_pos he hx).le))

theorem affine_step {e : ℝ} (he : Side e) (s : ℝ) :
    sweep e id (s+80) - sweep e id s = ∫ x in region e, jac x * 80 := by
  unfold sweep
  rw [← MeasureTheory.integral_sub (full_integrable he continuous_id _)
    (full_integrable he continuous_id _)]
  simp only [id_eq,← mul_sub,← add_assoc,add_sub_cancel_left]

/-- The raw third forward difference fails at positive squared radii, too. -/
theorem raw_five {e : ℝ} (he : Side e) :
    step 80 (step 80 (step 80 (sweep e ramp))) (-245) < 0 := by
  unfold step
  norm_num
  rw [ramp_late he (by norm_num : (-175:ℝ) ≤ -5),ramp_late he (by norm_num : (-175:ℝ) ≤ -85),
    ramp_late he (by norm_num : (-175:ℝ) ≤ -165)]
  have a := affine_step he (-245)
  have b := affine_step he (-165)
  have c := affine_step he (-85)
  norm_num at a b c
  linarith only [ramp_early he,a,b,c]

end Nine

end KneserPoulsenHigherLiftSystems
