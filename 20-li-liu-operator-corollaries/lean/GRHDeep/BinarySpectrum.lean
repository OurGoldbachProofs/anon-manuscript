module

/- Quantitative versions of GRHPillars.GridSpectrum, MeSplit and Decompose
   (Apache-2.0). Keep all Mellin constants through the frequency split. -/
public import GRHPillars.PrimeEstimates

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeep.Binary
noncomputable section
open GRHPillars GRHPillars.Sharp GRHPillars.Contour MeasureTheory Set

theorem spectral_cost :
    pointConstant ≤ 10^6 ∧ variationCost ≤ 12 * 10^11 := by
  have h : (1:ℝ)/12 ≤ Real.log (12/11) := by
    have h' := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 12/11)
    norm_num at h'
    linarith
  have h0 : 0 < Real.log (12/11) := by linarith
  have hr : (Real.log (12/11))⁻¹ ≤ 12 := by
    rw [← one_div,div_le_iff₀ h0]
    linarith
  have hp : pointConstant ≤ 1000000 := by
    unfold pointConstant logControlConstant
    linarith
  have hv : variationConstant ≤ 500000 := by
    have hc : Osc.countConstant ≤ 156 := by
      rw [Osc.countConstant,div_le_iff₀ h0]
      linarith
    have hm := mul_le_mul hc (show 2 * Real.pi ≤ 8 by linarith [Real.pi_lt_four])
      (by positivity) (by norm_num)
    unfold variationConstant Osc.errorConstant
    linarith
  refine ⟨by norm_num; exact hp, ?_⟩
  unfold variationCost localCost
  linarith

/-- An explicit amplitude controlling both full and truncated synthesis. -/
theorem spectrum (hg : PrimitiveGRH) :
    ∀ (X : ℝ), 8 ≤ X → ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ X →
    ∀ χ : DirichletCharacter ℂ q, ∃ A : ℝ → ℂ,
      Integrable A ∧ (∀ t : ℝ, ‖A t‖ ≤ amplitude (10^8) X / (1+|t|)) ∧
      (∀ x ∈ Icc (X/8) (2*X), ‖cumul (charCoeff χ) x - synth (line X) A x‖ ≤ 2 * L X) ∧
      ∀ T : ℝ, 1 ≤ T → ∀ x ∈ Icc (X/8) (2*X),
        ‖synth (line X) A x - synth (line X) ((Icc (-T) T).indicator A) x‖^2 ≤
          12800 * (amplitude (10^8) X)^2 * X := by
  let C : ℝ := 10^8
  let D := pointConstant
  have hd : 0 < D := point_pos
  have hv := variationCost_pos
  have hcost : D ≤ 10^6 := spectral_cost.1
  have hvar := spectral_cost.2
  intro X hX q _ hq χ
  obtain ⟨A, hi, hm, ha, hs, hvA⟩ := variation_spectrum hg X hX q hq χ
  have hD := amp_pos hd hX
  have hC : 48 * amplitude D X ≤ amplitude C X := by
    unfold amplitude
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by unfold C; linarith) (sq_nonneg _)
  refine ⟨A, hi, fun t => (ha t).trans
    (div_le_div_of_nonneg_right (by linarith) (by positivity)), hs, ?_⟩
  intro T hT x hx
  let B := (Icc (-T) T).indicator A
  have hb : Integrable B := hi.indicator measurableSet_Icc
  have hx0 := mem_Ioi.mp (left_pos hX hx)
  have hx1 : 0 ≤ x^(line X) := by positivity
  rw [Me.synth_sub _ hi hb hx0]
  have hn : ‖synth (line X) (A-B) x‖ ≤ 8 * amplitude C X * x^(line X) := by
    by_cases hx' : 2 ≤ x
    · refine (synth_difference hX (hi.sub hb) hx hx').trans
        (mul_le_mul_of_nonneg_right ?_ hx1)
      have hsup (t : ℝ) : ‖A t‖ ≤ amplitude D X :=
        (ha t).trans (div_le_self hD.le (le_add_of_nonneg_right (abs_nonneg _)))
      have hd' : gap X ≤ 1 := (gap_le hX).trans (by norm_num)
      have ht := high_variation hi hsup hD.le hT (gap_pos hX) hd'
      refine (mul_le_mul_of_nonneg_left (ht.trans (add_le_add_left hvA _))
        (show (0 : ℝ) ≤ 48 by norm_num)).trans ?_
      unfold amplitude
      rw [← mul_assoc 2, ← add_mul, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by unfold C; linarith) (sq_nonneg _)
    · have hL : L X ≤ 48 := by
        unfold L
        linarith [Real.log_le_sub_one_of_pos (show 0 < 3*X by linarith), hx.1]
      have hmass : (∫ t, ‖(A-B) t‖) ≤ 8 * amplitude D X * L X := by
        refine (integral_mono (hi.sub hb).norm hi.norm (fun t => ?_)).trans hm
        by_cases ht : t ∈ Icc (-T) T <;> simp [B, ht]
      refine (norm_synth hX hx).trans (mul_le_mul_of_nonneg_right (hmass.trans ?_) hx1)
      linarith only [hC, mul_le_mul_of_nonneg_left hL hD.le]
  refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (pow_cost hX hx) (sq_nonneg _)).trans_eq ?_
  ring

theorem mellin_split :
    ∀ (X c T M : ℝ) (A : ℝ → ℂ),
    8 ≤ X → 1/2 < c → c ≤ 1 → X^(2*c) ≤ 100*X → 1 ≤ T → 0 < M →
    Integrable A → (∀ t : ℝ, ‖A t‖ ≤ M / (1+|t|)) →
    ∃ G D : ℝ → ℂ, G = synth c ((Set.Icc (-T) T).indicator A) ∧
      (∀ x : ℝ, 0 < x → HasDerivAt G (D x) x) ∧
      ContinuousOn D (Set.Ioi 0) ∧
      (∫ x in X/8..2*X, ‖D x‖^2) ≤ 6400 * M^2 * T ∧
      (∫ x in X/8..2*X, ‖synth c A x - G x‖^2) ≤ 6400 * M^2 * X^2 / T := by
  intro X c T M A hX hc hc1 hpow hT hM hA h
  have hX0 : 0 < X := by linarith
  have hT0 := zero_lt_one.trans_le hT
  have hc0 : 0 ≤ c := by linarith
  have ha : 0 < X / 8 := by positivity
  have hab : X/8 ≤ 2*X := by linarith
  let B := (Icc (-T) T).indicator A
  have hB : Integrable B := hA.indicator measurableSet_Icc
  obtain ⟨hi, h2, hmass⟩ := Me.low_mass hc0 hc1 hM hT0 hA h
  refine ⟨synth c B, synth (c-1) (Me.mult c B), rfl,
    fun x hx => Me.synth_deriv hc1 hB hi hx, Me.synth_cont (c-1) hi, ?_, ?_⟩
  · have hD := Me.synth_energy (c := c-1) ha hab hi h2 (by norm_num : (0:ℝ) ≤ 3200)
      (fun x hx => (Me.weights hX0 hc0 hc1 hpow x hx).1)
    exact hD.trans ((mul_le_mul_of_nonneg_left hmass (by norm_num : (0:ℝ) ≤ 3200)).trans_eq
      (by ring))
  · obtain ⟨h2', hmass'⟩ := Me.high_mass hT0 hM hA h
    have hF := Me.synth_energy (c := c) ha hab (hA.sub hB) h2'
      (by positivity : 0 ≤ 800*X^2) (fun x hx => (Me.weights hX0 hc0 hc1 hpow x hx).2)
    calc
      _ = ∫ x in X/8..2*X, ‖synth c (A-B) x‖^2 := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hab]
        intro x hx
        exact congrArg (fun z : ℂ => ‖z‖^2) (Me.synth_sub c hA hB (ha.trans_le hx.1))
      _ ≤ _ := hF
      _ ≤ 800*X^2*(2*M^2/T) := mul_le_mul_of_nonneg_left hmass' (by positivity)
      _ = 1600 * M^2 * X^2 / T := by ring
      _ ≤ _ := by gcongr; norm_num

/-- A differentiable approximation with uniform numerical control of both errors. -/
theorem explicit_profile (hg : PrimitiveGRH) (X T : ℝ) (hX : 8 ≤ X)
    (hT : 1 ≤ T) (htu : T ≤ X) (q : ℕ) [NeZero q] (hq : (q:ℝ) ≤ X)
    (χ : DirichletCharacter ℂ q) :
    ∃ G D : ℝ → ℂ, Profile (charCoeff χ) X T (budget 6400 (10^8) X) G D := by
  let C : ℝ := 10^8
  have hC : 0 < C := by unfold C; positivity
  have hK : (0:ℝ) < 6400 := by norm_num
  obtain ⟨A,hA,ha,hsharp,hcut⟩ := spectrum hg X hX q hq χ
  obtain ⟨G,D,hg,hd,hc,hlo,hhi⟩ := mellin_split X (line X) T (amplitude C X) A hX
    (line_mem hX).1 (by linarith [(line_mem hX).2]) (line_cost hX) hT (amp_pos hC hX) hA ha
  obtain ⟨hl,he,hh⟩ := profile_bounds hX hC hK hT htu
  rw [intervalIntegral.integral_of_le (by linarith : X/8 ≤ 2*X)] at hlo
  refine ⟨G,D,hd,hc,hlo.trans hl,?_,?_⟩
  · intro x hx
    have hs' := pow_le_pow_left₀ (norm_nonneg _) (hsharp x hx) 2
    rw [hg]
    refine (sq_diff _ (synth (line X) A x) _).trans (le_trans ?_ he)
    linarith only [hs', hcut T hT x hx]
  · have hcg : ContinuousOn G (Ioi 0) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
    exact (high_bulk hX (Me.synth_cont _ hA) hcg hsharp hhi).trans hh

end
end GRHDeep.Binary
