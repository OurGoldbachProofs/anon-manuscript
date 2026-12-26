module

/- Numerical versions of GRHDeep.BinarySpectrum and BinaryArc (Apache-2.0)
   using a sixth-power budget and the uninflated Perron amplitude. -/
public import GRHDeepExt.GoldbachSpectrum
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeepExt.Ternary
noncomputable section
open GRHPillars GRHPillars.Sharp MeasureTheory

theorem profile (hg : PrimitiveGRH) (X T : ℝ) (hX : 8 ≤ X) (hL : 150 ≤ L X)
    (hT : 1 ≤ T) (htu : T ≤ X) (q : ℕ) [NeZero q] (hq : (q:ℝ) ≤ X)
    (χ : DirichletCharacter ℂ q) :
    ∃ G D : ℝ → ℂ, Profile (charCoeff χ) X T (12 * 10^11 * L X^6) G D := by
  let A := spec X (B χ X)
  have hC : (0:ℝ) < 23/10 := by norm_num
  have hx : 0 < X := by linarith
  have ht : 0 < T := by linarith
  have hℓ : 1 ≤ L X := one_L hX
  obtain ⟨hi,hm,ha⟩ := spectrum_estimates hC hX
    (cont_spec hX (cont_B hg χ hX)).aestronglyMeasurable (spectrum_bound hg χ hX hL hq)
  obtain ⟨G,D,hg',hd,hc,hlo,hhi⟩ := GRHDeep.Binary.mellin_split X (line X) T (amplitude (23/10) X) A hX
    (line_mem hX).1 (by linarith [(line_mem hX).2]) (line_cost hX) hT (amp_pos hC hX) hi ha
  obtain ⟨hl,_,hh⟩ := profile_bounds hX hC (by norm_num : (0:ℝ) < 6400) hT htu
  have hR : budget 6400 (23/10) X ≤ 12 * 10^11 * L X^6 := by
    unfold budget amplitude
    linarith only [sq_nonneg (L X^2),mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 150) hL 2) (sq_nonneg (L X^2))]
  rw [intervalIntegral.integral_of_le (by linarith : X/8 ≤ 2*X)] at hlo
  refine ⟨G,D,hd,hc,hlo.trans (hl.trans (mul_le_mul_of_nonneg_right hR ht.le)),?_,?_⟩
  · intro x hx'
    let A₀ := (Set.Icc (-T) T).indicator A
    have h₀ : Integrable A₀ := hi.indicator measurableSet_Icc
    have hmass : (∫ t, ‖(A-A₀) t‖) ≤ 8 * amplitude (23/10) X * L X := by
      refine (integral_mono (hi.sub h₀).norm hi.norm (fun t => ?_)).trans hm
      by_cases hu : t ∈ Set.Icc (-T) T <;> simp [A₀, A, hu]
    have ha' := pow_le_pow_left₀ (show 0 ≤ ∫ t, ‖(A-A₀) t‖ from
      integral_nonneg (fun _ => norm_nonneg _)) hmass 2
    have hb := (edge_synthesis (A := A-A₀) hX hx').trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha' hx.le) (by norm_num))
    have hs := pow_le_pow_left₀ (norm_nonneg _) (sharp_error hg hX χ hx') 2
    rw [hg']
    refine (sq_diff _ (synth (line X) A x) _).trans ?_
    rw [Me.synth_sub _ hi h₀ (left_pos hX hx')]
    change ‖cumul (charCoeff χ) x - synth (line X) A x‖^2 ≤ _ at hs
    have hsmall : L X ^ 2 ≤ L X ^ 6 * X :=
      (pow_le_pow_right₀ hℓ (by decide : 2 ≤ 6)).trans
        (le_mul_of_one_le_right (by positivity) (by linarith))
    unfold amplitude at hb
    linarith only [hs,hb,hsmall,sq_nonneg (L X)]
  · have hcg : ContinuousOn G (Set.Ioi 0) := fun x hx' => (hd x hx').continuousAt.continuousWithinAt
    exact (high_bulk hX (Me.synth_cont _ hi) hcg (fun _ hu => sharp_error hg hX χ hu) hhi).trans
      (hh.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hR (sq_nonneg _)) ht.le))

theorem char_value (hg : PrimitiveGRH) (X : ℝ) (hX : 8 ≤ X) (hL : 150 ≤ L X)
    (l r q : ℕ) [NeZero q] (hl : X/4 ≤ l) (hr : (r:ℝ) ≤ 2*X) (hq : (q:ℝ) ≤ X)
    (χ : DirichletCharacter ℂ q) (Δ : ℝ) (hd : 1/X ≤ Δ) (hu : Δ ≤ 1/2) :
    (∫ β in -Δ..Δ, ‖charPoly χ l r β‖^2) ≤ 334 * 10^12 * L X^6 * X * Δ := by
  have hx : 0 < X := by linarith
  have hd' : 0 < Δ := lt_of_lt_of_le (by positivity) hd
  by_cases hlr : l ≤ r
  · have hT : 1 ≤ X*Δ := by rw [mul_comm]; exact (div_le_iff₀ hx).mp hd
    have htu : X*Δ ≤ X := mul_le_of_le_one_right hx.le (by linarith)
    obtain ⟨G,D,hp⟩ := profile hg X (X*Δ) hX hL hT htu q hq χ
    refine (sharp_interval hX hd' hl hr hlr hp).trans ?_
    rw [← mul_assoc]
    gcongr ?_ * _ * _ * _
    norm_num
  · simp only [charPoly, Finset.Icc_eq_empty_of_lt (lt_of_not_ge hlr), Finset.sum_empty,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      intervalIntegral.integral_zero]
    positivity

open GRHPillars.Derivative in
theorem char_energy (hg : PrimitiveGRH) (X : ℝ) (hX : 8 ≤ X) (hL : 150 ≤ L X)
    (l r q : ℕ) [NeZero q] (hl : X/4 ≤ l) (hr : (r:ℝ) ≤ 2*X) (hq : (q:ℝ) ≤ X)
    (χ : DirichletCharacter ℂ q) (Δ : ℝ) (hlo : 1/X ≤ Δ) (hhi : Δ ≤ 1/2) :
    (∫ β in -Δ..Δ, Ar.energy X (charPoly χ l r) β) ≤
      (54 * 10^15 * L X^2) * Real.log (3*X)^4 * X * Δ := by
  unfold Ar.energy
  have hx : 0 < X := by linarith
  have hd : 0 ≤ Δ := le_trans (by positivity) hlo
  have hsum := char_value hg X hX hL l r q hl hr hq χ Δ hlo hhi
  have hder := integral_d χ l r (K := 334 * 10^12 * L X^6 * X * Δ) hx hr hd (by positivity)
    (fun j => char_value hg X hX hL _ r q
      (hl.trans (Nat.cast_le.mpr (le_max_left l (j+1)))) hr hq χ Δ hlo hhi)
  rw [intervalIntegral.integral_add ((continuous_sq χ l r).intervalIntegrable _ _)
    ((continuous_d χ l r X).intervalIntegrable _ _)]
  have hpi : (4 * Real.pi)^2 ≤ 160 := by
    exact (pow_le_pow_left₀ (by positivity)
      (show 4 * Real.pi ≤ 63/5 by linarith [Real.pi_lt_d2]) 2).trans (by norm_num)
  refine (add_le_add hsum hder).trans ?_
  change _ ≤ (54 * 10^15 * L X^2) * L X^4 * X * Δ
  have h0 : 0 ≤ L X ^ 6 * X * Δ := by positivity
  linarith only [h0,mul_le_mul_of_nonneg_right hpi h0]

open GRHPillars.Ar in
theorem grid (hg : PrimitiveGRH) (X : ℝ) (hX : 8 ≤ X) (hL : 150 ≤ L X) :
    Grid X (11 * 10^16 * L X^6) := by
  intro l r q hl hr hq hqx Δ hΔ hu
  let : NeZero q := ⟨Nat.ne_of_gt hq⟩
  have hx : 0 < X := by linarith
  have hd : 0 ≤ Δ := le_trans (by positivity) hΔ
  have hb := integrate_energy (Finset.range q) (fun a => energy X (gridSum l r q a))
    (fun χ : DirichletCharacter ℂ q => energy X (charPoly χ l r))
    (fun _ => energy_cont _ _ _) (fun _ => energy_cont _ _ _) hd (by positivity)
    (grid_pointwise (l := l) hX hr hqx)
    (fun χ => char_energy hg X hX hL l r q hl hr hqx χ Δ hΔ hu)
  rw [DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q] at hb
  refine hb.trans ((combine hX hd q (54 * 10^15 * L X^2)).trans ?_)
  change (2 * _ + _) * L X^4 * _ * _ * _ ≤ _
  have h : 2 * (54 * 10^15 * L X^2) + 8192 ≤ 11 * 10^16 * L X^2 := by
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 150) hL 2]
  rw [show 11 * 10^16 * L X^6 = 11 * 10^16 * L X^2 * L X^4 by ring]
  gcongr

end
end GRHDeepExt.Ternary
