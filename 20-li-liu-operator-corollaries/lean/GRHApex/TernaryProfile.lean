module

/- Adapts GRHPillars.MeSplit and GRHDeepExt.GoldbachGrid (Apache-2.0).
   Separate the mean-square error from the larger pointwise cut error. -/
public import GRHApex.TernarySpectrum

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApex.Ternary
noncomputable section
open GRHPillars GRHPillars.Sharp MeasureTheory Set
open scoped Classical

theorem weights {X : ℝ} (hX : 8 ≤ X) (x : ℝ) (hx : x ∈ Icc (X/8) (2*X)) :
    (x^(line X-1))^2 * x ≤ 2 ∧ (x^line X)^2 * x ≤ 8 * X^2 := by
  have hx0 : 0 < x := by linarith [hx.1]
  have he : x^(2 * gap X) ≤ 2 := by
    refine (Real.rpow_le_rpow hx0.le (by linarith [hx.2] : x ≤ 3*X)
      (by linarith [gap_pos hX])).trans ?_
    rw [Real.rpow_def_of_pos (by linarith), ← Real.le_log_iff_exp_le (by norm_num)]
    change L X * (2*gap X) ≤ _
    have hl : 0 < L X := by linarith [one_L hX]
    unfold gap
    rw [← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith only [hl,mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le hl.le]
  have hs : (x^line X)^2 ≤ 2 * x := by
    rw [← Real.rpow_mul_natCast hx0.le, Nat.cast_ofNat, show line X * 2 = 2*gap X+1 by
      unfold line; ring, Real.rpow_add_one hx0.ne']
    gcongr
  constructor
  · rw [Real.rpow_sub hx0, Real.rpow_one]
    calc
      _ = (x^line X)^2 / x := by field_simp
      _ ≤ 2 := (div_le_iff₀ hx0).mpr hs
  · exact (mul_le_mul (hs.trans (mul_le_mul_of_nonneg_left hx.2 (by norm_num))) hx.2
      hx0.le (by linarith)).trans_eq (by ring)

theorem mellin_split {X T M : ℝ} (A : ℝ → ℂ)
    (hX : 8 ≤ X) (hT : 1 ≤ T) (hM : 0 < M)
    (hA : Integrable A) (h : ∀ t : ℝ, ‖A t‖ ≤ M / (1+|t|)) :
    ∃ G D : ℝ → ℂ, G = synth (line X) ((Set.Icc (-T) T).indicator A) ∧
      (∀ x : ℝ, 0 < x → HasDerivAt G (D x) x) ∧
      ContinuousOn D (Set.Ioi 0) ∧
      (∫ x in X/8..2*X, ‖D x‖^2) ≤ 4 * M^2 * T ∧
      (∫ x in X/8..2*X, ‖synth (line X) A x - G x‖^2) ≤ 16 * M^2 * X^2 / T := by
  let c := line X
  have hc1 : c ≤ 1 := by unfold c; linarith [(line_mem hX).2]
  have hc0 : 0 ≤ c := by unfold c; linarith [(line_mem hX).1]
  have hX0 : 0 < X := by linarith
  have hT0 := zero_lt_one.trans_le hT
  have ha : 0 < X / 8 := by positivity
  have hab : X/8 ≤ 2*X := by linarith
  let B := (Icc (-T) T).indicator A
  have hB : Integrable B := hA.indicator measurableSet_Icc
  obtain ⟨hi, h2, hmass⟩ := Me.low_mass hc0 hc1 hM hT0 hA h
  refine ⟨synth c B, synth (c-1) (Me.mult c B), rfl,
    fun x hx => Me.synth_deriv hc1 hB hi hx, Me.synth_cont (c-1) hi, ?_, ?_⟩
  · have hD := Me.synth_energy (c := c-1) ha hab hi h2 (by norm_num : (0:ℝ) ≤ 2)
      (fun x hx => (weights hX x hx).1)
    exact hD.trans ((mul_le_mul_of_nonneg_left hmass (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      (by ring))
  · obtain ⟨h2', hmass'⟩ := Me.high_mass hT0 hM hA h
    have hF := Me.synth_energy (c := c) ha hab (hA.sub hB) h2'
      (by positivity : 0 ≤ 8*X^2) (fun x hx => (weights hX x hx).2)
    calc
      _ = ∫ x in X/8..2*X, ‖synth c (A-B) x‖^2 := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hab]
        intro x hx
        exact congrArg (fun z : ℂ => ‖z‖^2) (Me.synth_sub c hA hB (ha.trans_le hx.1))
      _ ≤ _ := hF
      _ ≤ 8*X^2*(2*M^2/T) := mul_le_mul_of_nonneg_left hmass' (by positivity)
      _ = _ := by ring

theorem profile (hg : PrimitiveGRH) (X T : ℝ) (hx1 : 100 ≤ X) (hL : 132 ≤ L X)
    (hT : 1 ≤ T) (htu : T ≤ X) (q : ℕ) [NeZero q] (hq : (q:ℝ) ≤ X)
    (χ : DirichletCharacter ℂ q) :
    ∃ G D : ℝ → ℂ, Profile (charCoeff χ) X T (1600000 * L X^6) G D ∧
      (∫ x in Ioc (X/8) (2*X), ‖D x‖^2) ≤ 5000 * L X^6 * T ∧
      (∫ x in Ioc (X/8) (2*X), ‖cumul (charCoeff χ) x - G x‖^2) ≤
        5000 * L X^6 * X^2 / T := by
  let A := spec X (B χ X)
  let M := 1500 * L X ^ 2
  have hX : 8 ≤ X := by linarith
  have hl : 0 < L X := by linarith
  have hM : 0 < M := by unfold M; positivity
  have hx : 0 < X := by linarith
  have ht : 0 < T := by linarith
  have hd0 : 0 < 4 * gap X := by linarith [gap_pos hX]
  have hs := spectrum hg χ hx1 hL hq
  have hw := (tail_integrable hd0).const_mul M
  have hi : Integrable A := hw.mono' (cont_spec hX (cont_B hg χ hX)).aestronglyMeasurable
      (Filter.Eventually.of_forall hs)
  have hm : (∫ t, ‖A t‖) ≤ 3000 * L X^3 := by
    refine (integral_mono hi.norm hw hs).trans_eq ?_
    rw [integral_const_mul, tail_mass hd0]
    unfold M gap
    field_simp
    ring
  have ha (t : ℝ) : ‖A t‖ ≤ M / (1+|t|) := by
    refine (hs t).trans ?_
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hM.le
    simpa only [Real.rpow_neg_one, tailWeight] using
      Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (abs_nonneg t) : 1 ≤ 1+|t|)
        (by linarith : -1-4*gap X ≤ -1)
  obtain ⟨G,D,hg',hd,hc,hlo,hhi⟩ := mellin_split A hX hT hM hi ha
  have hℓ := one_L hX
  have h6 : 132^2 * L X^4 ≤ L X^6 := by
    have hp := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 132) hL 2) (by positivity : 0 ≤ L X ^ 4)
    exact hp.trans_eq (by ring)
  have h2 : L X ^ 2 ≤ L X ^ 4 := pow_le_pow_right₀ hℓ (by decide)
  have h4 : L X ^ 4 ≤ L X ^ 6 := pow_le_pow_right₀ hℓ (by decide)
  have hR : 5000 * L X^6 ≤ 1600000 * L X^6 := by gcongr; norm_num
  rw [intervalIntegral.integral_of_le (by linarith : X/8 ≤ 2*X)] at hlo
  have hl' := hlo.trans (mul_le_mul_of_nonneg_right (show 4 * M^2 ≤ 5000 * L X^6 by
    unfold M; linarith only [h6,sq_nonneg (L X^2)]) ht.le)
  have hcg : ContinuousOn G (Set.Ioi 0) := fun x hx' => (hd x hx').continuousAt.continuousWithinAt
  have hh : (∫ x in Ioc (X/8) (2*X), ‖cumul (charCoeff χ) x - G x‖^2) ≤
      5000 * L X^6 * X^2 / T := by
    have e : 16 * M^2 * X^2 / T = 16 * amplitude (1499/100000) X ^2 * X^2 / T := by
      unfold M amplitude; ring
    rw [e] at hhi
    refine (high_bulk hX (Me.synth_cont _ hi) hcg (fun _ hu => sharp_error hg hX χ hu) hhi).trans ?_
    rw [← e, ← mul_div_assoc, add_div' _ _ _ ht.ne', div_le_div_iff_of_pos_right ht]
    have hb : 16 * L X^2 + 2*(16*M^2) ≤ 5000 * L X^6 := by
      unfold M
      linarith only [h6,h2,sq_nonneg (L X^2)]
    linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg X),
      mul_le_mul_of_nonneg_left htu (by positivity : 0 ≤ L X^2 * X)]
  refine ⟨G,D,⟨hd,hc,hl'.trans (mul_le_mul_of_nonneg_right hR ht.le),?_,
    hh.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hR (sq_nonneg _)) ht.le)⟩,
    hl',hh⟩
  intro x hx'
  let A₀ := (Set.Icc (-T) T).indicator A
  have h₀ : Integrable A₀ := hi.indicator measurableSet_Icc
  have hmass : (∫ t, ‖(A-A₀) t‖) ≤ 3000 * L X^3 := by
    refine (integral_mono (hi.sub h₀).norm hi.norm (fun t => ?_)).trans hm
    by_cases hu : t ∈ Set.Icc (-T) T <;> simp [A₀, A, hu]
  have ha' := pow_le_pow_left₀ (show 0 ≤ ∫ t, ‖(A-A₀) t‖ from
    integral_nonneg (fun _ => norm_nonneg _)) hmass 2
  have hb := (GRHDeepExt.Ternary.edge_synthesis (A := A-A₀) hX hx').trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha' hx.le) (by norm_num))
  have hsharp := pow_le_pow_left₀ (norm_nonneg _) (sharp_error hg hX χ hx') 2
  rw [hg']
  refine (pow_le_pow_left₀ (norm_nonneg _)
    (norm_sub_le_norm_sub_add_norm_sub _ (synth (line X) A x) _) 2).trans ?_
  rw [Me.synth_sub _ hi h₀ (left_pos hX hx')]
  change ‖cumul (charCoeff χ) x - synth (line X) A x‖^2 ≤ _ at hsharp
  have hsmall : L X ^ 2 ≤ L X ^ 6 * X :=
    (h2.trans h4).trans (le_mul_of_one_le_right (by positivity) (by linarith))
  linarith only [hsharp,hb,hsmall,sq_nonneg (L X),
    sq_nonneg (16 * ‖cumul (charCoeff χ) x - synth (line X) A x‖ - ‖synth (line X) (A-A₀) x‖)]

end
end GRHApex.Ternary
