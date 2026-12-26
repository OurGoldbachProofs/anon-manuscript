module

/- Adapted from GRHCanon.TernaryProfile (Apache-2.0).
   Adapts GRHPillars.MeBand, MeEnergy, Decompose and GRHApex.TernaryProfile
   (Apache-2.0). Retain the factor 1/(2π) in Mellin Plancherel. -/
public import GRHSynthesis.TernarySpectrum
public import GRHCanon.TernaryProfile
public import GRHApex.TernaryProfile

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHSynthesis.Ternary
noncomputable section
open MeasureTheory Set Filter FourierTransform Complex
open GRHPillars GRHPillars.Sharp GRHPillars.Me
open scoped Classical Topology

open GRHCanon.Ternary (tail_bound low_mass weights)

lemma outside_bound {T M : ℝ} (hT : 0 < T) {A : ℝ → ℂ}
    (t : ℝ) (h : ‖A t‖ * |t| ≤ M) :
    ‖(A - (Icc (-T) T).indicator A) t‖ ^ 2 ≤ tail T M t + tail T M (-t) := by
  rw [Pi.sub_apply]
  by_cases ht : t ∈ Icc (-T) T
  · rw [indicator_of_mem ht, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact add_nonneg (tail_nonneg hT M t) (tail_nonneg hT M (-t))
  rw [indicator_of_notMem ht, sub_zero]
  rcases lt_or_ge t (-T) with hlt | hle
  · have ht' : T < -t := by linarith
    apply le_add_of_nonneg_of_le (tail_nonneg hT M t)
    exact tail_bound hT ht' (by simpa [abs_of_neg (by linarith : t < 0)] using h)
  · have ht' : T < t := lt_of_not_ge fun hge => ht ⟨hle,hge⟩
    apply le_add_of_le_of_nonneg _ (tail_nonneg hT M (-t))
    exact tail_bound hT ht' (by simpa [abs_of_pos (hT.trans ht')] using h)

/-- Only the tail beyond 64T pays the global spectral constant. -/
lemma high_mass {T M H : ℝ} (hT : 0 < T) {A : ℝ → ℂ}
    (hA : Integrable A) (hm : ∀ t : ℝ, |t| ≤ 64*T → ‖A t‖ * |t| ≤ M)
    (hh : ∀ t : ℝ, ‖A t‖ * |t| ≤ H) :
    let B := A - (Icc (-T) T).indicator A
    MemLp B 2 ∧ (∫ t, ‖B t‖ ^ 2) ≤ 2*(M^2+H^2/64)/T := by
  intro B
  have hb : Integrable B := hA.sub (hA.indicator measurableSet_Icc)
  have hu : 0 < 64*T := by positivity
  obtain ⟨hi, he⟩ := tail_int hT M
  obtain ⟨hj, hf⟩ := tail_int hu H
  have h (t : ℝ) : ‖B t‖^2 ≤
      (tail T M t + tail T M (-t)) + (tail (64*T) H t + tail (64*T) H (-t)) := by
    by_cases ht : |t| ≤ 64*T
    · exact le_add_of_le_of_nonneg (outside_bound hT t (hm t ht))
        (add_nonneg (tail_nonneg hu H t) (tail_nonneg hu H (-t)))
    have ha : t ∉ Icc (-(64*T)) (64*T) := mt abs_le.mpr ht
    have ht' : t ∉ Icc (-T) T := fun h => ht ((abs_le.mpr h).trans (by linarith))
    refine le_add_of_nonneg_of_le (add_nonneg (tail_nonneg hT M t) (tail_nonneg hT M (-t))) ?_
    simpa only [B,Pi.sub_apply,indicator_of_notMem ha,indicator_of_notMem ht']
      using outside_bound hu (A := A) t (hh t)
  obtain ⟨h2, h3⟩ := spectral_majorant hb ((hi.add hi.comp_neg).add (hj.add hj.comp_neg)) h
  refine ⟨h2, h3.trans_eq ?_⟩
  rw [integral_add' (hi.add hi.comp_neg) (hj.add hj.comp_neg)]
  simp only [Pi.add_apply]
  rw [integral_add hi hi.comp_neg, integral_neg_eq_self (tail T M), he,
    integral_add hj hj.comp_neg, integral_neg_eq_self (tail (64*T) H), hf]
  ring

theorem profile (hg : PrimitiveGRH) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {X T : ℝ} (hx : 100 ≤ X) (hL : 72 ≤ L X) (hq : (q:ℝ)^2 ≤ 3*X)
    (hT : 1 ≤ T) (htu : T ≤ X) (htq : ((q:ℝ)*(2+T))^2 ≤ 1000 * X) :
    ∃ G D : ℝ → ℂ,
      (∀ x : ℝ, 0 < x → HasDerivAt G (D x) x) ∧
      ContinuousOn D (Ioi 0) ∧
      (∫ x in Ioc (X/8) (2*X), ‖D x‖^2) ≤ 180 * L X^4 * T ∧
      (∫ x in Ioc (X/8) (2*X), ‖cumul (charCoeff χ) x - G x‖^2) ≤
        1000 * L X^4 * X^2 / T := by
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
  have hb (t : ℝ) (ht : t ∈ Icc (-T) T) : ‖mult c A t‖ ≤ 18 * L X ^ 2 := by
    refine low_spectrum hg χ hx hL t (le_trans ?_ htq)
    have : |t| ≤ T := abs_le.mpr ht
    gcongr
  obtain ⟨hi, h2, hmass⟩ := low_mass hT0 hA hb
  refine ⟨G, synth (c-1) (mult c F), fun x hx => synth_deriv hc1 hF hi hx,
    synth_cont (c-1) hi, ?_, ?_⟩
  · rw [← intervalIntegral.integral_of_le hab]
    have hD := GRHCanon.Ternary.synth_energy (c := c-1) ha hab hi h2 (by norm_num : (0:ℝ) ≤ 5/18)
      (fun x hx => (weights hX x hx).1.trans (by norm_num))
    refine hD.trans ((mul_le_mul_of_nonneg_left hmass (by norm_num : (0:ℝ) ≤ 5/18)).trans ?_)
    linarith only [show 0 ≤ L X^4 * T by positivity]
  · have hm (t : ℝ) (ht : |t| ≤ 64*T) : ‖A t‖ * |t| ≤ 20 * L X^2 := by
      have hf : ((q:ℝ)*(2+|t|))^2 ≤ 4096000 * X := by
        have hh : (q:ℝ)*(2+|t|) ≤ (q:ℝ)*(64*(2+T)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith only [pow_le_pow_left₀ (by positivity) hh 2, htq]
      have hi : |t| ≤ ‖(c:ℂ) + t*I‖ := by
        simpa using Complex.abs_im_le_norm ((c:ℂ) + t*I)
      have hm' : ‖mult c A t‖ ≤ 20 * L X^2 := middle_spectrum hg χ hx hL t hf
      rw [mult,norm_mul] at hm'
      exact (mul_le_mul_of_nonneg_left hi (norm_nonneg _)).trans hm'
    obtain ⟨h2',hmass'⟩ := high_mass hT0 hA hm (high_spectrum hg χ hx hL hq)
    have hS := GRHCanon.Ternary.synth_energy (c := c) ha hab (hA.sub hF) h2'
      (by positivity : 0 ≤ 10/9*X^2)
      (fun x hx => (weights hX x hx).2.trans_eq (by ring))
    have he : (∫ x in X/8..2*X, ‖synth c A x - G x‖^2) ≤
        20/9 * amplitude (20/100000) X^2 * X^2 / T := by
      calc
        _ = ∫ x in X/8..2*X, ‖synth c (A-F) x‖^2 := by
          apply intervalIntegral.integral_congr
          rw [uIcc_of_le hab]
          intro x hx
          exact congrArg (fun z : ℂ => ‖z‖^2) (synth_sub c hA hF (ha.trans_le hx.1))
        _ ≤ _ := hS.trans ((mul_le_mul_of_nonneg_left hmass' (by positivity : 0 ≤ 10/9*X^2)).trans
          (by unfold amplitude; field_simp; linarith only [show 0 ≤ X^2 * L X^4 by positivity, show 0 ≤ L X^4 by positivity]))
    refine (GRHCanon.Ternary.high_bulk (w := charCoeff χ) hX (synth_cont _ hA) (synth_cont _ hF)
      (fun _ hu => sharp_error hg hX χ hu) he).trans ?_
    rw [← mul_div_assoc, add_div' _ _ _ hT0.ne', div_le_div_iff_of_pos_right hT0]
    unfold amplitude
    have h24 : 72^2 * L X ^ 2 ≤ L X ^ 4 := by
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 72)
        hL 2) (sq_nonneg _)).trans_eq (by ring)
    linarith only [mul_le_mul_of_nonneg_right h24 (sq_nonneg X),
      mul_le_mul_of_nonneg_left htu (show 0 ≤ L X^2*X by positivity),
      show 0 ≤ L X^4*X^2 by positivity]

end
end GRHSynthesis.Ternary
