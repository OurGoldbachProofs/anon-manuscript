import PoissonMaster.Variance
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory Set
namespace PoissonMaster.Schur

/-- Fubini on the region where a translated child still sees the parent.
The horizontal sections are [u x,v x], the vertical sections [0,φ t]. -/
theorem section_swap {w g φ u v : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hw : IntervalIntegrable w volume 0 r) (hg : IntervalIntegrable g volume (-r) r)
    (hm : Measurable φ) (hφ : ∀ t ∈ Icc (-r) r, φ t ∈ Icc 0 r)
    (huv : ∀ x ∈ Icc 0 r, u x ≤ v x ∧ Icc (-r) r ∩ {t | x ≤ φ t} = Icc (u x) (v x)) :
    IntervalIntegrable (fun x => w x * (∫ t in u x..v x, g t)) volume 0 r ∧
    IntervalIntegrable (fun t => (∫ x in 0..φ t, w x) * g t) volume (-r) r ∧
    (∫ x in 0..r, w x * (∫ t in u x..v x, g t)) =
      ∫ t in -r..r, (∫ x in 0..φ t, w x) * g t := by
  let F := fun x t => if x ≤ φ t then w x * g t else (0:ℝ)
  have hrr : -r ≤ r := by linarith
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hr).mp hw
  have hj := (intervalIntegrable_iff_integrableOn_Icc_of_le hrr).mp hg
  have hf : Integrable (Function.uncurry F)
      ((volume.restrict (Icc 0 r)).prod (volume.restrict (Icc (-r) r))) := by
    exact (Integrable.mul_prod hi hj).indicator
      (measurableSet_le measurable_fst (hm.comp measurable_snd))
  have hx : EqOn (fun x => ∫ t in Icc (-r) r, F x t)
      (fun x => w x * (∫ t in u x..v x, g t)) (Icc 0 r) := by
    intro x h
    have h₁ : F x = {t | x ≤ φ t}.indicator (fun t => w x * g t) := by
      ext t
      simp [F, Set.indicator]
    dsimp only
    rw [h₁, setIntegral_indicator (measurableSet_le measurable_const hm), (huv x h).2,
      integral_const_mul, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (huv x h).1]
  have ht : EqOn (fun t => ∫ x in Icc 0 r, F x t)
      (fun t => (∫ x in 0..φ t, w x) * g t) (Icc (-r) r) := by
    intro t h
    have h₁ : (fun x => F x t) = (Iic (φ t)).indicator (fun x => w x * g t) := by
      ext x
      simp [F, Set.indicator]
    have h₂ : Icc (0:ℝ) r ∩ Iic (φ t) = Icc 0 (φ t) := by
      ext x
      simp only [mem_inter_iff,mem_Icc,mem_Iic]
      exact ⟨fun h' => ⟨h'.1.1,h'.2⟩, fun h' => ⟨⟨h'.1,h'.2.trans (hφ t h).2⟩,h'.2⟩⟩
    dsimp only
    rw [h₁, setIntegral_indicator measurableSet_Iic, h₂, integral_mul_const,
      integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (hφ t h).1]
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hr).mpr
    (IntegrableOn.congr_fun hf.integral_prod_left hx measurableSet_Icc),
    (intervalIntegrable_iff_integrableOn_Icc_of_le hrr).mpr
      (IntegrableOn.congr_fun hf.integral_prod_right ht measurableSet_Icc), ?_⟩
  rw [intervalIntegral.integral_of_le hr, intervalIntegral.integral_of_le hrr,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc,
    ← setIntegral_congr_fun measurableSet_Icc hx, ← setIntegral_congr_fun measurableSet_Icc ht]
  exact integral_integral_swap hf

/-- Integral of the averaged translation on the child interval, with measure dt/2. -/
def shiftedMean (r : ℝ) (g : ℝ → ℝ) (x : ℝ) :=
  ((∫ t in (2*x-r)..r, g t) + (∫ t in -r..(r-2*x), g t))/4

theorem shift_swap {w g : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hw : IntervalIntegrable w volume 0 r) (hg : IntervalIntegrable g volume (-r) r) :
    IntervalIntegrable (fun x => w x * shiftedMean r g x) volume 0 r ∧
    (∫ x in 0..r, w x * shiftedMean r g x) =
      (∫ t in -r..r, crossWeight r w t * g t)/2 := by
  have h₁ := section_swap (φ := fun t => (r+t)/2) (u := fun x => 2*x-r) (v := fun _ => r)
    hr hw hg (by fun_prop)
    (by intro t ht; obtain ⟨ht₁,ht₂⟩ := ht; constructor <;> linarith)
    (by
      intro x h
      obtain ⟨hx,hy⟩ := h
      refine ⟨by linarith, ?_⟩
      ext t
      simp only [mem_inter_iff,mem_Icc,mem_ofPred_eq]
      constructor
      · rintro ⟨⟨_,ht⟩,hu⟩; exact ⟨by linarith,ht⟩
      · rintro ⟨ht,hu⟩; exact ⟨⟨by linarith,hu⟩,by linarith⟩)
  have h₂ := section_swap (φ := fun t => (r-t)/2) (u := fun _ => -r) (v := fun x => r-2*x)
    hr hw hg (by fun_prop)
    (by intro t ht; obtain ⟨ht₁,ht₂⟩ := ht; constructor <;> linarith)
    (by
      intro x h
      obtain ⟨hx,hy⟩ := h
      refine ⟨by linarith, ?_⟩
      ext t
      simp only [mem_inter_iff,mem_Icc,mem_ofPred_eq]
      constructor
      · rintro ⟨⟨ht,_⟩,hu⟩; exact ⟨ht,by linarith⟩
      · rintro ⟨ht,hu⟩; exact ⟨⟨ht,by linarith⟩,by linarith⟩)
  have h₃ : (fun x => w x * shiftedMean r g x) = fun x =>
      (w x * (∫ t in (2*x-r)..r, g t) + w x*(∫ t in -r..(r-2*x), g t))/4 := by
    ext x; unfold shiftedMean; ring
  have h₄ : (fun t => crossWeight r w t * g t) = fun t =>
      ((∫ x in 0..(r+t)/2, w x)*g t + (∫ x in 0..(r-t)/2, w x)*g t)/2 := by
    ext t; unfold crossWeight; ring
  rw [h₃,h₄]
  refine ⟨(h₁.1.add h₂.1).div_const 4, ?_⟩
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add h₁.1 h₂.1,
    h₁.2.2, h₂.2.2, intervalIntegral.integral_div, intervalIntegral.integral_add h₁.2.1 h₂.2.1]
  ring

theorem shift_unweighted {g : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hg : IntervalIntegrable g volume (-r) r) :
    IntervalIntegrable (shiftedMean r g) volume 0 r ∧
    (∫ x in 0..r, shiftedMean r g x) = (r/2)*((∫ t in -r..r, g t)/2) := by
  have h := shift_swap (w := fun _ => 1) hr intervalIntegrable_const hg
  have hc : crossWeight r (fun _ => 1) = fun _ => r/2 := by
    ext t
    unfold crossWeight
    rw [intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
    ring
  simp only [one_mul, hc, intervalIntegral.integral_const_mul] at h
  exact ⟨h.1,h.2.trans (by ring)⟩

theorem shiftedMean_eq {g : ℝ → ℝ} {r x : ℝ} (hg : IntervalIntegrable g volume (-r) r)
    (hx : 0 ≤ x) (hy : x ≤ r) :
    shiftedMean r g x = (∫ t in -(r-x)..(r-x), (g (t+x)+g (t-x))/2)/2 := by
  have hrr : -r ≤ r := by linarith
  have hab : -(r-x) ≤ r-x := by linarith
  have hplus : IntervalIntegrable (fun t => g (t+x)) volume (-(r-x)) (r-x) :=
    (hg.comp_add_right x).mono_set (by
      rw [uIcc_of_le hab,uIcc_of_le (show -r-x ≤ r-x by linarith)]
      exact Icc_subset_Icc (by linarith) le_rfl)
  have hminus : IntervalIntegrable (fun t => g (t-x)) volume (-(r-x)) (r-x) :=
    (hg.comp_sub_right x).mono_set (by
      rw [uIcc_of_le hab,uIcc_of_le (show -r+x ≤ r+x by linarith)]
      exact Icc_subset_Icc (by linarith) (by linarith))
  unfold shiftedMean
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add hplus hminus,
    intervalIntegral.integral_comp_add_right, intervalIntegral.integral_comp_sub_right,
    show -(r-x)+x = 2*x-r by ring, sub_add_cancel, show -(r-x)-x = -r by ring,
    show r-x-x = r-2*x by ring]
  ring

end PoissonMaster.Schur
