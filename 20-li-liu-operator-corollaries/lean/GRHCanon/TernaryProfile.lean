module

/- Adapts GRHPillars.MeBand, MeEnergy, Decompose and GRHApex.TernaryProfile
   (Apache-2.0). Retain the factor 1/(2π) in Mellin Plancherel. -/
public import GRHCanon.TernarySpectrum
public import GRHApex.TernaryProfile

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHCanon.Ternary
noncomputable section
open MeasureTheory Set Filter FourierTransform Complex
open GRHPillars GRHPillars.Sharp GRHPillars.Me
open scoped Classical Topology

lemma low_mass {c M T : ℝ} (hT : 0 < T)
    {A : ℝ → ℂ} (hA : Integrable A) (h : ∀ t ∈ Icc (-T) T, ‖mult c A t‖ ≤ M) :
    let B := mult c ((Icc (-T) T).indicator A)
    Integrable B ∧ MemLp B 2 ∧ (∫ t, ‖B t‖ ^ 2) ≤ 2*T*M^2 := by
  intro B
  have hm : AEStronglyMeasurable B volume := by
    exact (hA.indicator measurableSet_Icc).aestronglyMeasurable.mul
      (show AEStronglyMeasurable (fun t : ℝ => (c:ℂ) + t * I) volume by fun_prop)
  have hb : ∀ t, ‖B t‖ ≤ (Icc (-T) T).indicator (fun _ => M) t := by
    intro t
    by_cases ht : t ∈ Icc (-T) T
    · simpa only [B, mult, indicator_of_mem ht] using h t ht
    · simp [B, mult, indicator_of_notMem ht]
  have hi := (const_int T M).mono' hm (Eventually.of_forall hb)
  have hs : ∀ t, ‖B t‖^2 ≤ (Icc (-T) T).indicator (fun _ => M^2) t := by
    intro t
    apply (pow_le_pow_left₀ (norm_nonneg _) (hb t) 2).trans
    by_cases ht : t ∈ Icc (-T) T <;> simp [ht]
  obtain ⟨h2, h3⟩ := spectral_majorant hi (const_int T (M^2)) hs
  refine ⟨hi, h2, h3.trans_eq ?_⟩
  rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc,
    max_eq_left (by linarith : 0 ≤ T - -T), smul_eq_mul]
  ring

lemma tail_bound {T M u : ℝ} (hT : 0 < T) (hu : T < u)
    {z : ℂ} (hz : ‖z‖ * u ≤ M) : ‖z‖^2 ≤ tail T M u := by
  have hu0 := hT.trans hu
  rw [tail, indicator_of_mem (mem_Ioi.mpr hu), Real.rpow_neg hu0.le, Real.rpow_two,
    ← div_eq_mul_inv, ← div_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((le_div_iff₀ hu0).mpr hz) 2

lemma outside_bound {T M : ℝ} (hT : 0 < T) {A : ℝ → ℂ}
    (h : ∀ t : ℝ, ‖A t‖ * |t| ≤ M) (t : ℝ) :
    ‖(A - (Icc (-T) T).indicator A) t‖ ^ 2 ≤ tail T M t + tail T M (-t) := by
  rw [Pi.sub_apply]
  by_cases ht : t ∈ Icc (-T) T
  · rw [indicator_of_mem ht, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact add_nonneg (tail_nonneg hT M t) (tail_nonneg hT M (-t))
  rw [indicator_of_notMem ht, sub_zero]
  rcases lt_or_ge t (-T) with hlt | hle
  · have ht' : T < -t := by linarith
    apply le_add_of_nonneg_of_le (tail_nonneg hT M t)
    exact tail_bound hT ht' (by simpa [abs_of_neg (by linarith : t < 0)] using h t)
  · have ht' : T < t := lt_of_not_ge fun hge => ht ⟨hle,hge⟩
    apply le_add_of_le_of_nonneg _ (tail_nonneg hT M (-t))
    exact tail_bound hT ht' (by simpa [abs_of_pos (hT.trans ht')] using h t)

/-- Tail energy for the undifferentiated inverse transform. -/
lemma high_mass {T M : ℝ} (hT : 0 < T) {A : ℝ → ℂ}
    (hA : Integrable A) (h : ∀ t : ℝ, ‖A t‖ * |t| ≤ M) :
    let B := A - (Icc (-T) T).indicator A
    MemLp B 2 ∧ (∫ t, ‖B t‖ ^ 2) ≤ 2*M^2/T := by
  intro B
  have hb : Integrable B := hA.sub (hA.indicator measurableSet_Icc)
  obtain ⟨hi, he⟩ := tail_int hT M
  obtain ⟨h2, h3⟩ := spectral_majorant hb (hi.add hi.comp_neg) (outside_bound hT h)
  refine ⟨h2, h3.trans_eq ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hi hi.comp_neg, integral_neg_eq_self (tail T M), he]
  ring

lemma synth_point {c x B : ℝ} (A : ℝ → ℂ) (hx : 0 < x)
    (hb : (x ^ c)^2 * x ≤ 6 * B) :
    ‖synth c A x‖^2 ≤ B * (‖𝓕 A (-(Real.log x / (2 * Real.pi)))‖^2 * (x⁻¹ / (2 * Real.pi))) := by
  let p := 2 * Real.pi
  have hp : 6 ≤ p := by unfold p; linarith [Real.pi_gt_three]
  have hp0 := show 0 < p by linarith
  rw [synth_sq c A hx]
  let y := ‖𝓕 A (-(Real.log x / p))‖^2
  change (1/p)^2 * (x^c)^2 * y ≤ B * (y * (x⁻¹ / p))
  have hy : 0 ≤ y := sq_nonneg _
  calc
    _ = ((x ^ c)^2 * x / p) * (y * (x⁻¹ / p)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ hp0).mpr (hb.trans (by
        have h : 0 ≤ B := by linarith only [hb, show 0 ≤ (x ^ c)^2 * x by positivity]
        linarith only [mul_le_mul_of_nonneg_left hp h]))) (by positivity)

/-- Local Mellin Plancherel with a bound for the weight including the Jacobian. -/
lemma synth_energy {a b c B : ℝ} (ha : 0 < a) (hab : a ≤ b) {A : ℝ → ℂ}
    (hA : Integrable A) (h2 : MemLp A 2) (hB : 0 ≤ B)
    (h : ∀ x ∈ Icc a b, (x ^ c)^2 * x ≤ 6 * B) :
    (∫ x in a..b, ‖synth c A x‖^2) ≤ B * ∫ t, ‖A t‖^2 := by
  have hx : ∀ x ∈ uIcc a b, 0 < x :=
    fun x h => ha.trans_le ((uIcc_of_le hab ▸ h : x ∈ Icc a b).1)
  have hc : ContinuousOn (synth c A) (uIcc a b) :=
    (synth_cont c hA).mono (fun x h => hx x h)
  have hl : ContinuousOn (fun x => Real.log x) (uIcc a b) :=
    continuousOn_id.log fun x h => (hx x h).ne'
  have hf := (fourier_cont hA).comp_continuousOn (hl.div_const (2 * Real.pi)).neg
  have hd : ContinuousOn (fun x : ℝ => x⁻¹ / (2 * Real.pi)) (uIcc a b) :=
    (continuousOn_id.inv₀ (fun x h => (hx x h).ne')).div_const _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (log_energy ha hab hA h2) hB)
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hab (hc.norm.pow 2).intervalIntegrable
    (continuousOn_const.mul ((hf.norm.pow 2).mul hd)).intervalIntegrable
    (fun x hx => synth_point A (ha.trans_le hx.1) (h x hx))


theorem weights {X : ℝ} (hX : 8 ≤ X) (x : ℝ) (hx : x ∈ Icc (X/8) (2*X)) :
    (x^(line X-1))^2 * x ≤ 5/3 ∧ (x^line X)^2 * x ≤ 20/3 * X^2 := by
  have hx0 : 0 < x := by linarith [hx.1]
  have he : x^(2 * gap X) ≤ 5/3 := by
    refine (Real.rpow_le_rpow hx0.le (by linarith [hx.2] : x ≤ 3*X)
      (by linarith [gap_pos hX])).trans ?_
    rw [Real.rpow_def_of_pos (by linarith), ← Real.le_log_iff_exp_le (by norm_num)]
    change L X * (2*gap X) ≤ _
    have hl : 0 < L X := by linarith [one_L hX]
    unfold gap
    rw [← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have he : 1/2 ≤ Real.log (5/3) := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      apply le_of_sq_le_sq _ (by norm_num)
      rw [sq, ← Real.exp_add, show (1:ℝ)/2+1/2=1 by norm_num]
      linarith only [Real.exp_one_lt_d9]
    linarith only [hl,mul_le_mul_of_nonneg_right he hl.le]
  have hs : (x^line X)^2 ≤ 5/3 * x := by
    rw [← Real.rpow_mul_natCast hx0.le, Nat.cast_ofNat, show line X * 2 = 2*gap X+1 by
      unfold line; ring, Real.rpow_add_one hx0.ne']
    gcongr
  constructor
  · rw [Real.rpow_sub hx0, Real.rpow_one]
    calc
      _ = (x^line X)^2 / x := by field_simp
      _ ≤ 5/3 := (div_le_iff₀ hx0).mpr hs
  · exact (mul_le_mul (hs.trans (mul_le_mul_of_nonneg_left hx.2 (by norm_num))) hx.2
      hx0.le (by linarith)).trans_eq (by ring)

lemma high_bulk {X C T K : ℝ} {G : ℝ → ℂ} {w : ℕ → ℂ} (hX : 8 ≤ X) {F : ℝ → ℂ}
    (hF : ContinuousOn F (Ioi 0)) (hG : ContinuousOn G (Ioi 0))
    (hsharp : ∀ x ∈ Icc (X/8) (2*X), ‖cumul w x - F x‖ ≤ 2*L X)
    (hhigh : (∫ x in X/8..2*X, ‖F x - G x‖^2) ≤ K * amplitude C X ^ 2 * X^2 / T) :
    (∫ x in Ioc (X/8) (2*X), ‖cumul w x - G x‖^2) ≤
      408*L X^2 * X + 51/50*(K * amplitude C X ^ 2 * X^2 / T) := by
  have hab : X/8 ≤ 2*X := by linarith
  have hi : IntegrableOn (fun x => ‖F x - G x‖^2) (Ioc (X/8) (2*X)) :=
    (((hF.sub hG).norm.pow 2).mono (left_pos hX)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hc : IntegrableOn (fun _ : ℝ => 204 * L X^2) (Ioc (X/8) (2*X)) :=
    integrableOn_const (by simp)
  have hp (x : ℝ) (hx : x ∈ Ioc (X/8) (2*X)) :
      ‖cumul w x - G x‖^2 ≤ 204 * L X^2 + 51/50*‖F x - G x‖^2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _)
      (norm_sub_le_norm_sub_add_norm_sub _ (F x) _) 2).trans ?_
    have hh := pow_le_pow_left₀ (norm_nonneg _) (hsharp x (Ioc_subset_Icc_self hx)) 2
    linarith only [hh, sq_nonneg (50*‖cumul w x-F x‖-‖F x-G x‖)]
  have hsum := hc.add (Integrable.const_mul hi (51/50))
  have he := err_int (w := w) hX hG
  have hs : IntegrableOn (fun x => ‖cumul w x - G x‖^2) (Ioc (X/8) (2*X)) := by
    apply Integrable.mono' hsum (he.aestronglyMeasurable.norm.pow 2)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    simp only [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)]
    exact hp x hx
  refine (setIntegral_mono_on hs hsum measurableSet_Ioc hp).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hc (Integrable.const_mul hi (51/50)), setIntegral_const,
    Real.volume_real_Ioc_of_le hab, smul_eq_mul, integral_const_mul]
  rw [intervalIntegral.integral_of_le hab] at hhigh
  linarith only [hhigh, mul_nonneg (sq_nonneg (L X)) (show 0 ≤ X by linarith)]

theorem profile (hg : PrimitiveGRH) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {X T : ℝ} (hx : 100 ≤ X) (hL : 82 ≤ L X) (hq : (q:ℝ)^2 ≤ 3*X)
    (hT : 1 ≤ T) (htu : T ≤ X) (htq : ((q:ℝ)*(2+T))^2 ≤ 10000 * X) :
    ∃ G D : ℝ → ℂ,
      (∀ x : ℝ, 0 < x → HasDerivAt G (D x) x) ∧
      ContinuousOn D (Ioi 0) ∧
      (∫ x in Ioc (X/8) (2*X), ‖D x‖^2) ≤ 201 * L X^4 * T ∧
      (∫ x in Ioc (X/8) (2*X), ‖cumul (charCoeff χ) x - G x‖^2) ≤
        4900 * L X^4 * X^2 / T := by
  let A := spec X (B χ X)
  let c := line X
  let F := (Icc (-T) T).indicator A
  let G := synth c F
  have hX : 8 ≤ X := by linarith
  have hc1 : c ≤ 1 := by unfold c; linarith [(line_mem hX).2]
  have hT0 := zero_lt_one.trans_le hT
  have ha : 0 < X / 8 := by linarith
  have hab : X/8 ≤ 2*X := by linarith
  have hA : Integrable A := int_spec hg χ hX
  have hF : Integrable F := hA.indicator measurableSet_Icc
  have hb (t : ℝ) (ht : t ∈ Icc (-T) T) : ‖mult c A t‖ ≤ 19 * L X ^ 2 := by
    refine low_spectrum hg χ hx hL t (le_trans ?_ htq)
    have : |t| ≤ T := abs_le.mpr ht
    gcongr
  obtain ⟨hi, h2, hmass⟩ := low_mass hT0 hA hb
  refine ⟨G, synth (c-1) (mult c F), fun x hx => synth_deriv hc1 hF hi hx,
    synth_cont (c-1) hi, ?_, ?_⟩
  · rw [← intervalIntegral.integral_of_le hab]
    have hD := synth_energy (c := c-1) ha hab hi h2 (by norm_num : (0:ℝ) ≤ 5/18)
      (fun x hx => (weights hX x hx).1.trans (by norm_num))
    refine hD.trans ((mul_le_mul_of_nonneg_left hmass (by norm_num : (0:ℝ) ≤ 5/18)).trans ?_)
    linarith only [show 0 ≤ L X^4 * T by positivity]
  · obtain ⟨h2',hmass'⟩ := high_mass hT0 hA (high_spectrum hg χ hx hL hq)
    have hS := synth_energy (c := c) ha hab (hA.sub hF) h2'
      (by positivity : 0 ≤ 10/9*X^2)
      (fun x hx => (weights hX x hx).2.trans_eq (by ring))
    have he : (∫ x in X/8..2*X, ‖synth c A x - G x‖^2) ≤
        20/9 * amplitude (45/100000) X^2 * X^2 / T := by
      calc
        _ = ∫ x in X/8..2*X, ‖synth c (A-F) x‖^2 := by
          apply intervalIntegral.integral_congr
          rw [uIcc_of_le hab]
          intro x hx
          exact congrArg (fun z : ℂ => ‖z‖^2) (synth_sub c hA hF (ha.trans_le hx.1))
        _ ≤ _ := hS.trans ((mul_le_mul_of_nonneg_left hmass' (by positivity : 0 ≤ 10/9*X^2)).trans_eq
          (by unfold amplitude; ring))
    refine (high_bulk (w := charCoeff χ) hX (synth_cont _ hA) (synth_cont _ hF)
      (fun _ hu => sharp_error hg hX χ hu) he).trans ?_
    rw [← mul_div_assoc, add_div' _ _ _ hT0.ne', div_le_div_iff_of_pos_right hT0]
    unfold amplitude
    have h24 : 82^2 * L X ^ 2 ≤ L X ^ 4 := by
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 82)
        hL 2) (sq_nonneg _)).trans_eq (by ring)
    linarith only [mul_le_mul_of_nonneg_right h24 (sq_nonneg X),
      mul_le_mul_of_nonneg_left htu (show 0 ≤ L X^2*X by positivity),
      show 0 ≤ L X^4*X^2 by positivity]

end
end GRHCanon.Ternary
