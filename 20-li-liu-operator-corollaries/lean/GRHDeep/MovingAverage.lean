module

public import GRHDeep.LocalFactor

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
variable {a b h x y X : ℝ} {D G F : ℝ → ℂ}

lemma mono_shift_int {f : ℝ → ℝ} (hab : a ≤ b) (hh : 0 ≤ h)
    (hf : MonotoneOn f (Icc a (b+h))) :
    IntervalIntegrable (fun x => f (x+h) - f x) volume a b := by
  apply IntervalIntegrable.sub
  · apply MonotoneOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact hf.comp ((monotone_id.add_const h).monotoneOn _)
      (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  · apply MonotoneOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact hf.mono (Icc_subset_Icc le_rfl (by linarith))

/-- Telescoping of moving increments, including when the two windows overlap. -/
lemma mono_shift {f : ℝ → ℝ} (hab : a ≤ b) (hh : 0 ≤ h)
    (hf : MonotoneOn f (Icc a (b+h))) :
    (∫ x in a..b, f (x+h) - f x) ≤ h * (f (b+h) - f a) := by
  have hi {u v : ℝ} (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ b+h) :
      IntervalIntegrable f volume u v := by
    apply MonotoneOn.intervalIntegrable
    rw [uIcc_of_le huv]
    exact hf.mono (Icc_subset_Icc hu hv)
  have hi₁ := hi (by linarith : a ≤ a+h) (by linarith : a+h ≤ b+h) le_rfl
  have hi₂ := hi le_rfl hab (by linarith)
  have hi₃ := hi le_rfl (by linarith : a ≤ a+h) (by linarith)
  have hi₄ := hi hab (by linarith) le_rfl
  have hs : IntervalIntegrable (fun x => f (x+h)) volume a b := by
    simpa only [add_sub_cancel_right] using hi₁.comp_add_right h
  have hl := intervalIntegral.integral_mono_on (by linarith : a ≤ a+h)
    (intervalIntegrable_const (c := f a)) hi₃
    (fun x hx => hf ⟨le_rfl, by linarith⟩ ⟨hx.1,by linarith [hx.2]⟩ hx.1)
  have hu := intervalIntegral.integral_mono_on (by linarith : b ≤ b+h) hi₄
    (intervalIntegrable_const (c := f (b+h)))
    (fun x hx => hf ⟨hab.trans hx.1,hx.2⟩ ⟨by linarith,le_rfl⟩ hx.2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hl hu
  rw [intervalIntegral.integral_sub hs hi₂, intervalIntegral.integral_comp_add_right]
  linarith only [intervalIntegral.integral_add_adjacent_intervals hi₃ hi₁,
    intervalIntegral.integral_add_adjacent_intervals hi₂ hi₄, hl, hu]

lemma cont_int {E : Type} [NormedAddCommGroup E] {f : ℝ → E}
    (hc : ContinuousOn f (Ioi 0)) (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable f volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact hc.mono (fun _ hx => ha.trans_le hx.1)

lemma step_int (hc : ContinuousOn F (Ioi 0)) (ha : 0 < a) (hab : a ≤ b) (hh : 0 ≤ h) :
    IntervalIntegrable (fun x => ‖F (x+h) - F x‖^2) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  have hs : ContinuousOn (fun x => F (x+h)) (Icc a b) :=
    hc.comp (continuous_id.add continuous_const).continuousOn
      (fun x hx => show 0 < x+h by linarith [hx.1])
  exact (hs.sub (hc.mono (fun _ hx => ha.trans_le hx.1))).norm.pow 2

lemma diff_sq (hd : ∀ x : ℝ, 0 < x → HasDerivAt G (D x) x)
    (hc : ContinuousOn D (Ioi 0)) (hx : 0 < x) (hh : 0 < h) :
    ‖G (x+h) - G x‖^2 ≤ h * ∫ t in x..x+h, ‖D t‖^2 := by
  have hxy : x ≤ x+h := by linarith
  have hd' : ∀ t ∈ uIcc x (x+h), HasDerivAt G (D t) t := by
    rw [uIcc_of_le hxy]
    exact fun t ht => hd t (hx.trans_le ht.1)
  have hu := cont_int hc hx hxy
  let r := ‖G (x+h) - G x‖
  have hr : 0 ≤ r := norm_nonneg _
  have hl : r ≤ ∫ t in x..x+h, ‖D t‖ := by
    simpa only [intervalIntegral.integral_eq_sub_of_hasDerivAt hd' hu] using
      (norm_integral_le_integral_norm (f := D) (μ := volume) hxy)
  have hv : IntervalIntegrable (fun t => ‖D t‖^2) volume x (x+h) := cont_int (hc.norm.pow 2) hx hxy
  have he := intervalIntegral.integral_mono_on hxy (hu.norm.const_mul (2*r*h))
    (intervalIntegrable_const.add (hv.const_mul (h^2)))
    (fun t _ => show 2*r*h*‖D t‖ ≤ r^2 + h^2*‖D t‖^2 by
      nlinarith only [sq_nonneg (r - h*‖D t‖)])
  rw [intervalIntegral.integral_add intervalIntegrable_const (hv.const_mul _), intervalIntegral.integral_const,
    smul_eq_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at he
  apply le_of_mul_le_mul_left _ hh
  change h*r^2 ≤ _
  linarith only [he, mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2*r*h)]

lemma derivative_energy (hd : ∀ x : ℝ, 0 < x → HasDerivAt G (D x) x)
    (hc : ContinuousOn D (Ioi 0)) (ha : 0 < a) (hab : a ≤ b) (hh : 0 < h) :
    (∫ x in a..b, ‖G (x+h) - G x‖^2) ≤ h^2 * ∫ t in a..b+h, ‖D t‖^2 := by
  let P (u : ℝ) := ∫ t in a..u, ‖D t‖^2
  have hc' : ContinuousOn (fun t => ‖D t‖^2) (Ioi 0) := hc.norm.pow 2
  have adj {x y : ℝ} (hx : a ≤ x) (hy : x ≤ y) :
      P x + (∫ t in x..y, ‖D t‖^2) = P y :=
    intervalIntegral.integral_add_adjacent_intervals (cont_int hc' ha hx) (cont_int hc' (ha.trans_le hx) hy)
  have hm : MonotoneOn P (Icc a (b+h)) := by
    intro x hx y _ hxy
    rw [← adj hx.1 hxy]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hxy (fun _ _ => sq_nonneg _))
  have hg : ContinuousOn G (Ioi 0) :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  refine (intervalIntegral.integral_mono_on hab (step_int hg ha hab hh.le)
    ((mono_shift_int hab hh.le hm).const_mul h) ?_).trans ?_
  · intro x hx
    have he := adj hx.1 (show x ≤ x+h by linarith)
    rw [← he, add_sub_cancel_left]
    exact diff_sq hd hc (ha.trans_le hx.1) hh
  rw [intervalIntegral.integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (mono_shift hab hh.le hm) hh.le).trans_eq ?_
  simp only [P, intervalIntegral.integral_same, sub_zero, sq, mul_assoc]

lemma step_energy {R : ℝ} (hc : ContinuousOn F (Ioi 0))
    (ha : 0 < a) (hab : a ≤ b) (hh : 0 ≤ h)
    (hb : (∫ x in a..b+h, ‖F x‖^2) ≤ R) :
    (∫ x in a..b, ‖F (x+h) - F x‖^2) ≤ 4*R := by
  have hF : ContinuousOn (fun t => ‖F t‖^2) (Ioi 0) := hc.norm.pow 2
  have hi := cont_int hF ha (by linarith : a ≤ b+h)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc a (b+h))] (fun x => ‖F x‖^2) :=
    Eventually.of_forall fun _ => sq_nonneg _
  have hi₁ := cont_int hF ha hab
  have hi₂ : IntervalIntegrable (fun x => ‖F (x+h)‖^2) volume a b := by
    simpa only [add_sub_cancel_right] using
      (cont_int hF (by linarith : 0 < a+h) (by linarith : a+h ≤ b+h)).comp_add_right h
  refine (intervalIntegral.integral_mono_on hab (step_int hc ha hab hh)
    ((hi₂.const_mul 2).add (hi₁.const_mul 2)) (fun x _ => ?_)).trans ?_
  · simpa only [sub_zero, zero_sub, norm_neg] using Sharp.sq_diff (F (x+h)) 0 (F x)
  rw [intervalIntegral.integral_add (hi₂.const_mul 2) (hi₁.const_mul 2), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_right (fun x => ‖F x‖^2)]
  linarith only [hb, intervalIntegral.integral_mono_interval le_rfl hab (by linarith) hnn hi,
    intervalIntegral.integral_mono_interval (by linarith : a ≤ a+h) (by linarith) le_rfl hnn hi]

end Local
end
end GRHDeep
