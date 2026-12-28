import KneserPoulsenHigherLiftSystems.KphRegion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace KneserPoulsenHigherLiftSystems

namespace Nine

/-- Reduced integral of one wall including inverse distance, with the volume
of the perpendicular unit ball divided out. -/
def sweep (e : ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ x in region e, jac x * f (room x + s)

def Regular (f : ℝ → ℝ) : Prop := ContinuousOn f (Set.Ioi 0)

theorem jet_regular (b : ℝ) : Regular (jet 1 b) :=
  fun x hx => ((jet_deriv 1 b) x hx).continuousAt.continuousWithinAt

theorem Regular.step {f : ℝ → ℝ} (hf : Regular f) {h : ℝ} (hh : 0 < h) :
    Regular (step h f) := by
  have a : ContinuousOn (fun x : ℝ => x + h) (Set.Ioi 0) :=
    continuousOn_id.add continuousOn_const
  exact (ContinuousOn.comp hf a (fun x hx => Set.mem_Ioi.mpr (add_pos (show 0 < x from hx) hh))).sub hf

theorem sweep_integrable {e s : ℝ} (he : Side e) (hs : -1 ≤ s)
    {f : ℝ → ℝ} (hf : Regular f) :
    MeasureTheory.IntegrableOn (fun x => jac x * f (room x + s)) (region e)
      MeasureTheory.volume := by
  have ha : Set.MapsTo (fun x => room x + s) (region e) (Set.Ioi 0) := by
    intro x hx
    change 0 < room x + s
    linarith only [room_bound he hx,hs]
  exact ContinuousOn.integrableOn_compact (compact_region he)
    ((jac_cont he).mul (ContinuousOn.comp hf ((room_cont he).add continuousOn_const) ha))

theorem sweep_step {e h s : ℝ} (he : Side e) (hh : 0 < h) (hs : -1 ≤ s)
    {f : ℝ → ℝ} (hf : Regular f) :
    step h (sweep e f) s = sweep e (step h f) s := by
  unfold step sweep
  rw [← MeasureTheory.integral_sub (sweep_integrable he (by linarith : -1 ≤ s+h) hf)
      (sweep_integrable he hs hf)]
  simp only [mul_sub,add_assoc]

theorem sweep_neg {e s : ℝ} (he : Side e) (hs : -1 ≤ s)
    {f : ℝ → ℝ} (hf : Regular f) (hn : ∀ x, 0 < x → f x < 0) :
    sweep e f s < 0 := by
  have hp (x : X) (hx : x ∈ region e) : 0 < -(jac x * f (room x + s)) :=
    neg_pos.mpr (mul_neg_of_pos_of_neg (jac_pos he hx)
      (hn _ (by linarith only [room_bound he hx,hs])))
  apply neg_pos.mp
  unfold sweep
  rw [← MeasureTheory.integral_neg]
  apply (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae _
    (sweep_integrable he hs hf).neg).mpr
  · refine lt_of_lt_of_le (region_volume_pos he) (MeasureTheory.measure_mono ?_)
    exact fun x hx => ⟨(hp x hx).ne',hx⟩
  · exact (MeasureTheory.ae_restrict_iff' (closed_region e).measurableSet).mpr
      (MeasureTheory.ae_of_all _ (fun x hx => (hp x hx).le))

theorem sweep_twice {f : ℝ → ℝ} {e h s : ℝ} (he : Side e) (hh : 0 < h)
    (hs : -1 ≤ s) (hf : Regular f) :
    step h (step h (sweep e f)) s = sweep e (step h (step h f)) s := by
  rw [← sweep_step he hh hs (hf.step hh)]
  change step h (sweep e f) (s+h) - step h (sweep e f) s =
    sweep e (step h f) (s+h) - sweep e (step h f) s
  rw [sweep_step he hh (by linarith : -1 ≤ s+h) hf, sweep_step he hh hs hf]

/-- Both wall conventions, all forward steps and all shifts at least minus one. -/
theorem four_integrated {e h s : ℝ} (he : Side e) (hh : 0 < h) (hs : -1 ≤ s) :
    step h (step h (sweep e (jet 1 (1/2)))) s < 0 := by
  have hf := jet_regular (1/2)
  rw [sweep_twice he hh hs hf]
  exact sweep_neg he hs ((hf.step hh).step hh) (fun _ hx => four_strict hh hx)

/-- The padded five-coordinate test and the direct six-coordinate test coincide. -/
theorem six_integrated {e h s : ℝ} (he : Side e) (hh : 0 < h) (hs : -1 ≤ s) :
    step h (step h (step h (sweep e (jet 1 (3/2))))) s < 0 := by
  have hf := jet_regular (3/2)
  let f := jet 1 (3/2)
  change step h (step h (sweep e f)) (s+h) - step h (step h (sweep e f)) s < 0
  rw [sweep_twice he hh (by linarith : -1 ≤ s+h) hf, sweep_twice he hh hs hf]
  exact (sweep_step he hh hs ((hf.step hh).step hh)).trans_lt
    (sweep_neg he hs (((hf.step hh).step hh).step hh) (fun _ hx => six_strict hh hx))

end Nine

end KneserPoulsenHigherLiftSystems
