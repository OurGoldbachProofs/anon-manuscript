module

public import GRHDeep.ShiftEnergy

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeep
noncomputable section
open GRHPillars MeasureTheory Set Filter
open scoped Classical

namespace Local
open intervalIntegral
variable {a b h x : ℝ} {F : ℝ → ℂ}

def box (a h : ℝ) (F : ℝ → ℂ) (x : ℝ) :=
  h⁻¹ • ((∫ t in a..x+h, F t) - ∫ t in a..x, F t)

def slope (h : ℝ) (F : ℝ → ℂ) (x : ℝ) := h⁻¹ • (F (x+h) - F x)

lemma box_diff (hc : ContinuousOn F (Ioi 0)) (ha : 0 < a) (hh : 0 < h) (hx : a ≤ x) :
    HasDerivAt (box a h F) (slope h F x) x := by
  have hd (y : ℝ) (hy : a ≤ y) :
      HasDerivAt (fun t => ∫ z in a..t, F z) (F y) y :=
    integral_hasDerivAt_right (cont_int hc ha hy)
      (hc.stronglyMeasurableAtFilter isOpen_Ioi y (ha.trans_le hy))
      (hc.continuousAt (Ioi_mem_nhds (ha.trans_le hy)))
  have hd' : HasDerivAt (fun t => ∫ z in a..t+h, F z) (F (x+h)) x := by
    simpa only [Function.comp_def, mul_one, smul_eq_mul, one_smul] using
      (hd (x+h) (by linarith)).scomp x ((hasDerivAt_id' x).add_const h)
  exact (hd'.sub (hd x hx)).const_smul h⁻¹

lemma slope_cont (hc : ContinuousOn F (Ioi 0)) (ha : 0 < a) (hh : 0 < h) (b : ℝ) :
    ContinuousOn (slope h F) (Icc a b) := by
  have hs : ContinuousOn (fun x => F (x+h)) (Icc a b) :=
    hc.comp (continuous_id.add continuous_const).continuousOn
      (fun x hx => show 0 < x+h by linarith [hx.1])
  exact (hs.sub (hc.mono (fun _ hx => ha.trans_le hx.1))).const_smul h⁻¹

lemma box_error (hc : ContinuousOn F (Ioi 0)) (ha : 0 < a) (hh : 0 < h) (hx : a ≤ x) :
    h * ‖F x - box a h F x‖^2 ≤ ∫ u in Ioc 0 h, ‖F (x+u) - F x‖^2 := by
  have hx0 := ha.trans_le hx
  let g (u : ℝ) := F (x+u) - F x
  have hc' : ContinuousOn (fun u => F (x+u)) (Icc 0 h) :=
    hc.comp (continuous_const.add continuous_id).continuousOn
      (fun u hu => show 0 < x+u by linarith [hu.1])
  have hg : ContinuousOn g (Icc 0 h) := hc'.sub continuousOn_const
  have hi : IntervalIntegrable (fun u => F (x+u)) volume 0 h :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hh.le).mpr hc'.integrableOn_Icc
  have he : (∫ u in Ioc 0 h, g u) = h • (box a h F x - F x) := by
    unfold g box
    rw [← integral_of_le hh.le, intervalIntegral.integral_sub hi intervalIntegrable_const,
      integral_comp_add_left F, add_zero, intervalIntegral.integral_const, sub_zero,
      smul_sub, smul_inv_smul₀ hh.ne', ← integral_add_adjacent_intervals
        (cont_int hc ha hx) (cont_int hc hx0 (by linarith : x ≤ x+h)), add_sub_cancel_left]
  let r := ‖F x - box a h F x‖
  have hr : 0 ≤ r := norm_nonneg _
  have hl : h*r ≤ ∫ u in Ioc 0 h, ‖g u‖ := by
    refine le_trans ?_ (MeasureTheory.norm_integral_le_integral_norm g)
    rw [he,norm_smul,Real.norm_of_nonneg hh.le,norm_sub_rev]
  have ig : IntegrableOn g (Ioc 0 h) := hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have ig₂ : IntegrableOn (fun u => ‖g u‖^2) (Ioc 0 h) :=
    (hg.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have ik : IntegrableOn (fun _ => r^2) (Ioc 0 h) := integrableOn_const (by simp)
  have hv := setIntegral_mono_on (ig.norm.const_mul (2*r)) (ik.add ig₂) measurableSet_Ioc
    (fun u _ => show 2*r*‖g u‖ ≤ r^2 + ‖g u‖^2 by nlinarith only [sq_nonneg (r-‖g u‖)])
  simp only [Pi.add_apply,MeasureTheory.integral_const_mul,MeasureTheory.integral_add ik ig₂,
    setIntegral_const,Real.volume_real_Ioc_of_le hh.le,sub_zero,smul_eq_mul] at hv
  change h*r^2 ≤ ∫ u in Ioc 0 h, ‖g u‖^2
  linarith only [hv,mul_le_mul_of_nonneg_left hl hr]

theorem box_energy (hc : ContinuousOn F (Ioi 0)) (ha : 0 < a) (hh : 0 < h)
    {K : ℝ} (he : ∀ u ∈ Ioc 0 h, (∫ x in Ioc a b, ‖F (x+u) - F x‖^2) ≤ K) :
    (∫ x in Ioc a b, ‖F x - box a h F x‖^2) ≤ K := by
  let P (x u : ℝ) := ‖F (x+u) - F x‖^2
  have hi : Integrable (Function.uncurry P)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc 0 h))) := by
    rw [Measure.prod_restrict]
    have hc₁ : ContinuousOn (fun p : ℝ × ℝ => F (p.1+p.2)) (Icc a b ×ˢ Icc 0 h) :=
      hc.comp (continuous_fst.add continuous_snd).continuousOn
        (fun p hp => show 0 < p.1 + p.2 by linarith [hp.1.1,hp.2.1])
    have hc₂ : ContinuousOn (fun p : ℝ × ℝ => F p.1) (Icc a b ×ˢ Icc 0 h) :=
      hc.comp continuous_fst.continuousOn (fun _ hp => ha.trans_le hp.1.1)
    have hP : ContinuousOn (Function.uncurry P) (Icc a b ×ˢ Icc 0 h) :=
      (hc₁.sub hc₂).norm.pow 2
    exact (hP.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hG : ContinuousOn (box a h F) (Icc a b) :=
    fun x hx => (box_diff hc ha hh hx.1).continuousAt.continuousWithinAt
  have hf := hc.mono (show Icc a b ⊆ Ioi 0 from fun _ hx => ha.trans_le hx.1)
  have hi' : IntegrableOn (fun x => ‖F x - box a h F x‖^2) (Ioc a b) :=
    ((hf.sub hG).norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  apply le_of_mul_le_mul_left _ hh
  rw [← MeasureTheory.integral_const_mul]
  calc
    _ ≤ ∫ x in Ioc a b, ∫ u in Ioc 0 h, P x u :=
      setIntegral_mono_on (hi'.const_mul h) hi.integral_prod_left measurableSet_Ioc
        (fun _ hx => box_error hc ha hh hx.1.le)
    _ = ∫ u in Ioc 0 h, ∫ x in Ioc a b, P x u := integral_integral_swap hi
    _ ≤ ∫ _ in Ioc 0 h, K := setIntegral_mono_on hi.integral_prod_right
      (integrableOn_const (by simp)) measurableSet_Ioc he
    _ = _ := by rw [setIntegral_const, Real.volume_real_Ioc_of_le hh.le, sub_zero, smul_eq_mul]

end Local
end
end GRHDeep
