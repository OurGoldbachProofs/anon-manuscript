module

/- Ported from GRHClassical (Apache-2.0) with new module paths and namespace. -/

/- Adapted from CentralZeroDensity (Apache-2.0). Changed namespace and imports. -/

public import GRHPillars.Decompose
public import GRHPillars.MeArc

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars
noncomputable section
namespace Sharp

open MeasureTheory Complex Set
open scoped Classical

variable {a b X R T Δ : ℝ} {G D : ℝ → ℂ} {w : ℕ → ℂ}

def rate (β : ℝ) := 2 * Real.pi * I * β

lemma wave_diff (β x : ℝ) :
    HasDerivAt (fun u => phase (u*β)) (rate β * phase (x*β)) x := by
  rw [mul_comm (rate β)]
  simpa [phase, rate] using
    ((((hasDerivAt_id' x).mul_const β).ofReal_comp).const_mul
      (2 * (Real.pi : ℂ) * I)).cexp

lemma wave_cont (β : ℝ) : Continuous (fun x => phase (x*β)) :=
  continuous_iff_continuousAt.mpr fun x => (wave_diff β x).continuousAt

lemma wave_unit (y : ℝ) : ‖phase y‖ = 1 := by
  unfold phase
  rw [Complex.norm_exp]
  simp

lemma rate_le {β : ℝ} (hβ : β ∈ Icc (-Δ) Δ) : ‖rate β‖ ≤ 8*Δ := by
  rw [rate, norm_mul, norm_mul, norm_mul, norm_I, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
  norm_num
  have h := abs_le.mpr hβ
  nlinarith only [h, mul_le_mul_of_nonneg_right Real.pi_lt_four.le (abs_nonneg β)]

lemma abel_sum (w : ℕ → ℂ) (ha : 0 ≤ a) (hab : a ≤ b) (β : ℝ) :
    (∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, w k * phase (k*β)) =
      phase (b*β) * cumul w b - phase (a*β) * cumul w a -
      rate β * arc a b (cumul w) β := by
  let f := fun x => phase (x*β)
  have hd : deriv f = fun u => rate β * phase (u*β) := funext fun u => (wave_diff β u).deriv
  have hi : Continuous (deriv f) := hd.symm ▸ ((wave_cont β).const_mul (rate β))
  have h := sum_mul_eq_sub_sub_integral_mul w (f := f) ha hab
    (fun x _ => (wave_diff β x).differentiableAt) hi.continuousOn.integrableOn_Icc
  rw [hd] at h
  simp only [mul_assoc (rate β), integral_const_mul] at h
  exact (Finset.sum_congr rfl (fun k _ => mul_comm _ _)).trans h

lemma smooth_parts (hg : ∀ x : ℝ, 0 < x → HasDerivAt G (D x) x)
    (hc : ContinuousOn D (Ioi 0)) (ha : 0 < a) (hab : a ≤ b) (β : ℝ) :
    rate β * arc a b G β + arc a b D β =
      phase (b*β) * G b - phase (a*β) * G a := by
  have hpos : Icc a b ⊆ Ioi (0:ℝ) := fun _ h => ha.trans_le h.1
  have hG : ContinuousOn G (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact fun x hx => (hg x (hpos hx)).continuousAt.continuousWithinAt
  have hD : ContinuousOn D (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact hc.mono hpos
  have hφ := wave_cont β
  have hφ' := hφ.const_mul (rate β)
  have ideriv : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt G (D x) x := by
    rw [min_eq_left hab, max_eq_right hab]
    exact fun x hx => hg x (ha.trans hx.1)
  have h := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
    (u' := fun x => rate β * phase (x*β)) hφ.continuousOn hG (fun x _ => wave_diff β x)
    ideriv (hφ'.intervalIntegrable _ _) hD.intervalIntegrable
  rw [intervalIntegral.integral_add (f := fun x => rate β * phase (x*β) * G x)
    (g := fun x => phase (x*β) * D x) (hφ'.continuousOn.mul hG).intervalIntegrable
    (hφ.continuousOn.mul hD).intervalIntegrable, intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hab] at h
  simp only [mul_assoc (rate β), integral_const_mul] at h
  exact h

lemma corrected_sum (hg : ∀ x : ℝ, 0 < x → HasDerivAt G (D x) x)
    (hc : ContinuousOn D (Ioi 0)) (ha : 0 < a) (hab : a ≤ b) (β : ℝ) :
    (∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, w k * phase (k*β)) =
      phase (b*β) * (cumul w b - G b) - phase (a*β) * (cumul w a - G a) -
      rate β * arc a b (fun x => cumul w x - G x) β + arc a b D β := by
  have hG : ContinuousOn G (Icc a b) :=
    fun x hx => (hg x (ha.trans_le hx.1)).continuousAt.continuousWithinAt
  have he : arc a b (fun x => cumul w x - G x) β = arc a b (cumul w) β - arc a b G β := by
    have hi : IntegrableOn (fun t => phase (t*β) * cumul w t) (Icc a b) :=
      integrableOn_mul_sum_Icc w (m := 0) ha.le (wave_cont β).continuousOn.integrableOn_Icc
    have hj := ((wave_cont β).continuousOn.mul hG).integrableOn_Icc (μ := volume)
    unfold arc
    simp_rw [mul_sub]
    exact integral_sub (hi.mono_set Ioc_subset_Icc_self) (hj.mono_set Ioc_subset_Icc_self)
  rw [abel_sum w ha.le hab β, he]
  linear_combination -smooth_parts hg hc ha hab β

lemma four_sq (a b c d : ℂ) :
    ‖a - b - c + d‖^2 ≤ 4 * (‖a‖^2 + ‖b‖^2 + ‖c‖^2 + ‖d‖^2) := by
  have h (x y : ℂ) : ‖x-y‖^2 ≤ 2*‖x‖^2 + 2*‖y‖^2 := by
    simpa using sq_diff x 0 y
  rw [show a-b-c+d = a-b-(c-d) by ring]
  linarith only [h (a-b) (c-d), h a b, h c d]

lemma sum_bound (p : Profile w X T R G D) (hX : 8 ≤ X) (hab : a ≤ b)
    (ha : X/8 ≤ a) (hb : b ≤ 2*X) {β : ℝ} (hβ : β ∈ Icc (-Δ) Δ) :
    ‖∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, w k * phase (k*β)‖^2 ≤
      4 * (2*R*X + (8*Δ)^2 * ‖arc a b (fun x => cumul w x - G x) β‖^2 + ‖arc a b D β‖^2) := by
  rw [corrected_sum p.diff p.cont (by linarith) hab]
  refine (four_sq _ _ _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, wave_unit, wave_unit, one_mul, one_mul, mul_pow]
  have ha' := p.edge a ⟨ha,hab.trans hb⟩
  have hb' := p.edge b ⟨ha.trans hab,hb⟩
  have hr := pow_le_pow_left₀ (norm_nonneg _) (rate_le hβ) 2
  have ht := mul_le_mul_of_nonneg_right hr (sq_nonneg ‖arc a b (fun x => cumul w x - G x) β‖)
  linarith only [ha',hb',ht]

lemma restrict_energy {f : ℝ → ℂ}
    (hi : IntegrableOn (fun x => ‖f x‖^2) (Ioc (X/8) (2*X)))
    (ha : X/8 ≤ a) (hb : b ≤ 2*X) :
    (∫ x in Ioc a b, ‖f x‖^2) ≤ ∫ x in Ioc (X/8) (2*X), ‖f x‖^2 :=
  setIntegral_mono_set hi (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (Filter.Eventually.of_forall fun _ h => Ioc_subset_Ioc ha hb h)

lemma sum_cont (w : ℕ → ℂ) (a b : ℝ) :
    Continuous (fun β : ℝ => ‖∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, w k * phase (k*β)‖^2) := by
  unfold phase
  fun_prop

/-- Abel summation and two applications of ordinary Plancherel.
Only the error transform is multiplied by the small frequency. -/
theorem sum_energy (hX : 8 ≤ X) (hd : 0 < Δ) (hab : a ≤ b)
    (ha : X/8 ≤ a) (hb : b ≤ 2*X) (p : Profile w X (X*Δ) R G D) :
    (∫ β in -Δ..Δ, ‖∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, w k * phase (k*β)‖^2) ≤
      276 * R * X * Δ := by
  let E := fun x => cumul w x - G x
  have hx : 0 < X := by linarith
  have sub := Ioc_subset_Ioc ha hb
  have hie := err_int (w := w) hX p.cont_G
  have hse := p.err_sq_int hX
  have hdc := p.cont.mono (left_pos hX)
  have hid := (hdc.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
  have hsd : IntegrableOn (fun x => ‖D x‖^2) (Ioc (X/8) (2*X)) :=
    (hdc.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  obtain ⟨he,hE⟩ := arc_energy hd (f := E) (hie.mono_set sub) (hse.mono_set sub)
  obtain ⟨hd',hD⟩ := arc_energy hd (hid.mono_set sub) (hsd.mono_set sub)
  have e := hE.trans ((restrict_energy hse ha hb).trans p.high)
  have d := hD.trans ((restrict_energy hsd ha hb).trans p.low)
  have hi : IntervalIntegrable (fun _ => 2*R*X) volume (-Δ) Δ := intervalIntegrable_const
  have hce := he.const_mul ((8*Δ)^2)
  refine (intervalIntegral.integral_mono_on (neg_le_self hd.le)
    ((sum_cont w a b).intervalIntegrable _ _) (((hi.add hce).add hd').const_mul 4)
    (fun _ hβ => sum_bound p hX hab ha hb hβ)).trans ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hi.add hce) hd',
    intervalIntegral.integral_add hi hce, intervalIntegral.integral_const,
    smul_eq_mul, intervalIntegral.integral_const_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (le_refl _) (mul_le_mul_of_nonneg_left e (sq_nonneg _))) d) (by norm_num : (0:ℝ) ≤ 4)) ?_
  exact le_of_eq (by field_simp; ring)

end Sharp
end
end GRHPillars
