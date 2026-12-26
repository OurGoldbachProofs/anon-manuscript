module

/- Adapted from GRHApex.TernaryProfile and GRHPillars.Abel (Apache-2.0). -/
public import GRHSynthesisV2.PVSpectrum
public import GRHApex.TernaryProfile
public import GRHCanon.TernaryGrid

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHSynthesisV2.MV
noncomputable section
set_option maxHeartbeats 1000000

open GRHPillars GRHPillars.Sharp MeasureTheory Set
open scoped Classical

theorem profile (hg : PrimitiveGRH) {X T Z : ℝ} (hx1 : 100 ≤ X) (hL : 40 ≤ L X)
    (hT : 1 ≤ T) (htu : T ≤ X) {q : ℕ} [NeZero q] (hz : X ≤ Z) (hq : (q:ℝ) ≤ Z^2)
    (χ : DirichletCharacter ℂ q) :
    ∃ G D : ℝ → ℂ, Profile (charCoeff χ) X T ((650 * L X ^ 2 * L Z)^2) G D := by
  let A := spec X (B χ X)
  let M := 550 * L X * L Z
  have hX : 8 ≤ X := by linarith
  have hl : 0 < L X := by linarith
  have hz' : 1 ≤ L Z := one_L (hX.trans hz)
  have hM : 0 < M := by unfold M; positivity
  have hx : 0 < X := by linarith
  have ht : 0 < T := by linarith
  have hd0 : 0 < 3 * gap X := by linarith [gap_pos hX]
  have hs := spectrum hg χ hx1 hL hz hq
  have hw := (tail_integrable hd0).const_mul M
  have hi : Integrable A := hw.mono' (cont_spec hX (cont_B hg χ hX)).aestronglyMeasurable
      (Filter.Eventually.of_forall hs)
  have hm : (∫ t, ‖A t‖) ≤ 4400/3 * L X^2 * L Z := by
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
        (by linarith : -1-3*gap X ≤ -1)
  obtain ⟨G,D,hg',hd,hc,hlo,hhi⟩ := GRHApex.Ternary.mellin_split A hX hT hM hi ha
  have hm2 : L X ^ 2 ≤ L X ^ 2 * L Z ^ 2 :=
    le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hz')
  have hm4 : 40^2 * (L X^2*L Z^2) ≤ L X^4 * L Z^2 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hL 2)
      (by positivity : 0 ≤ L X^2 * L Z^2)).trans_eq (by ring)
  have hb : 16*L X^2 + 2*(16*M^2) ≤ (650*L X^2*L Z)^2 := by
    unfold M
    linarith only [hm4,hm2,sq_nonneg (L X)]
  rw [intervalIntegral.integral_of_le (by linarith : X/8 ≤ 2*X)] at hlo
  refine ⟨G,D,hd,hc,hlo.trans (mul_le_mul_of_nonneg_right
    (by linarith only [hb,sq_nonneg M,sq_nonneg (L X)]) ht.le),?_,?_⟩
  · intro x hx'
    let A₀ := (Set.Icc (-T) T).indicator A
    have h₀ : Integrable A₀ := hi.indicator measurableSet_Icc
    have hmass : (∫ t, ‖(A-A₀) t‖) ≤ 4400/3 * L X^2 * L Z := by
      refine (integral_mono (hi.sub h₀).norm hi.norm (fun t => ?_)).trans hm
      by_cases hu : t ∈ Set.Icc (-T) T <;> simp [A₀, A, hu]
    have ha' := pow_le_pow_left₀ (show 0 ≤ ∫ t, ‖(A-A₀) t‖ from
      integral_nonneg (fun _ => norm_nonneg _)) hmass 2
    have he := (GRHDeepExt.Ternary.edge_synthesis (A := A-A₀) hX hx').trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha' hx.le) (by norm_num))
    have hsharp := pow_le_pow_left₀ (norm_nonneg _) (sharp_error hg hX χ hx') 2
    rw [hg']
    refine (pow_le_pow_left₀ (norm_nonneg _)
      (norm_sub_le_norm_sub_add_norm_sub _ (synth (line X) A x) _) 2).trans ?_
    rw [Me.synth_sub _ hi h₀ (left_pos hX hx')]
    change ‖cumul (charCoeff χ) x - synth (line X) A x‖^2 ≤ _ at hsharp
    have hsmall : L X^2 ≤ L X^4*L Z^2*X :=
      (show L X^2 ≤ L X^4*L Z^2 by linarith only [hm4,hm2,sq_nonneg (L X)]).trans
        (le_mul_of_one_le_right (by positivity) (by linarith))
    linarith only [hsharp,he,hsmall,sq_nonneg (L X),
      sq_nonneg (16 * ‖cumul (charCoeff χ) x - synth (line X) A x‖ - ‖synth (line X) (A-A₀) x‖)]
  · have hcg : ContinuousOn G (Set.Ioi 0) := fun x hx' => (hd x hx').continuousAt.continuousWithinAt
    have e : M = amplitude ((550*L Z/L X-1)/100000) X := by
      unfold M amplitude; field_simp; ring
    rw [e] at hhi
    refine (high_bulk hX (Me.synth_cont _ hi) hcg (fun _ hu => sharp_error hg hX χ hu) hhi).trans ?_
    rw [← e, ← mul_div_assoc, add_div' _ _ _ ht.ne', div_le_div_iff_of_pos_right ht]
    linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg X),
      mul_le_mul_of_nonneg_left htu (by positivity : 0 ≤ L X^2 * X)]

theorem at_arc {a b R : ℝ} {f : ℝ → ℂ} (h : a ≤ b) (β : ℝ)
    (hi : IntegrableOn f (Icc a b))
    (hs : IntegrableOn (fun x => ‖f x‖^2) (Ioc a b))
    (he : (∫ x in Ioc a b, ‖f x‖^2) ≤ R) :
    ‖arc a b f β‖^2 ≤ (b-a)*R := by
  have hw : (∫ x in Ioc a b, ‖(1 : ℝ → ℂ) x‖^2) = b-a := by
    simp [Real.volume_real_Ioc_of_le h]
  simpa only [one_mul] using GRHCanon.Ternary.arc_point (v := (1:ℝ → ℂ)) β (by fun_prop) hw hi hs he

theorem arc_bound (hg : PrimitiveGRH) {X b T Z β : ℝ} (hx : 100 ≤ X) (hL : 40 ≤ L X)
    (hT : 1 ≤ T) (htu : T ≤ X) {q : ℕ} [NeZero q] (hz : X ≤ Z) (hq : (q:ℝ) ≤ Z^2)
    (χ : DirichletCharacter ℂ q) (ha : X ≤ b) (hb : b ≤ 2*X) (hβ : 8*|β| *X ≤ T) :
    ‖∑ k ∈ Finset.Ioc ⌊X⌋₊ ⌊b⌋₊, charCoeff χ k * phase (k*β)‖ ≤
      2600 * L X^2 * L Z * Real.sqrt X * Real.sqrt T := by
  have hX : 8 ≤ X := by linarith
  have h0 : 0 < X := by linarith
  have ht : 0 < T := by linarith
  have hz' := one_L (hX.trans hz)
  obtain ⟨G,D,p⟩ := profile hg hx hL hT htu hz hq χ
  let R := (650 * L X ^2 * L Z)^2
  have hp : X/8 ≤ X := by linarith
  have sub := Ioc_subset_Ioc hp hb
  have hpos : Icc X b ⊆ Ioi (0:ℝ) := fun _ h => h0.trans_le h.1
  have hi := (cumul_int (charCoeff χ) h0.le).sub ((p.cont_G.mono hpos).integrableOn_Icc (μ := volume))
  have he := p.err_sq_int hX
  have hd : IntegrableOn (fun x => ‖D x‖^2) (Ioc (X/8) (2*X)) :=
    ((p.cont.mono (left_pos hX)).norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hE := (at_arc ha β hi (he.mono_set sub) ((restrict_energy he hp hb).trans p.high)).trans
    (mul_le_mul_of_nonneg_right (show b-X ≤ X by linarith) (by positivity))
  rw [show cumul (charCoeff χ) - G = fun x => cumul (charCoeff χ) x - G x from rfl] at hE
  have hD := (at_arc ha β (p.cont.mono hpos).integrableOn_Icc (hd.mono_set sub)
    ((restrict_energy hd hp hb).trans p.low)).trans
    (mul_le_mul_of_nonneg_right (show b-X ≤ X by linarith) (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  refine (sum_bound p hX ha hp hb (abs_le.mp (le_refl |β|))).trans ?_
  have hB : (8*|β|)^2 * (X * (R*X^2/T)) ≤ R*X*T := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hβ 2)
      (by positivity : 0 ≤ R)]
  unfold R at hB
  simp only [mul_pow, Real.sq_sqrt h0.le,Real.sq_sqrt ht.le]
  linarith only [hD,(mul_le_mul_of_nonneg_left hE (sq_nonneg _)).trans hB,
    le_mul_of_one_le_right (show 0 ≤ (650*L X^2*L Z)^2 * X by positivity) hT]

end
end GRHSynthesisV2.MV
