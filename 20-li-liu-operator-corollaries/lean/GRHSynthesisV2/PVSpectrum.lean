module

/- Adapted from GRHCanon.TernarySpectrum (Apache-2.0).
   Adapted from GRHSynthesis.TernarySpectrum, GRHApex.TernarySpectrum and the growth and kernel estimates of GRHPillars.OscLocalDisk and
   GRHDeepExt.GoldbachSpectrum (Apache-2.0). Use the reflected factors
   and bound the differentiated and undifferentiated bands separately. -/
public import GRHCanon.TernarySpectrum
public import GRHPillars.Reciprocal
public import GRHDeepExt.GoldbachSpectrum

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHSynthesisV2.MV
noncomputable section
set_option maxHeartbeats 1500000
open GRHPillars GRHPillars.Sharp GRHPillars.Contour MeasureTheory Set Metric
open scoped Classical
open GRHCanon.Ternary (logDeriv_local_disk kernel)

variable {X : ℝ} {q : ℕ} [NeZero q]

open Complex in
theorem disk_bound (hg : PrimitiveGRH) (χ : DirichletCharacter ℂ q)
    (hX : 8 ≤ X) (hL : 40 ≤ L X) (t : ℝ) :
    ‖B χ X t‖ ≤ 34 * L X * Real.log (900 * (q:ℝ) * (2 + |t|)) := by
  let R : ℝ := 15 / 8
  have hR : 0 < R := by norm_num [R]
  let f := regularizedL χ
  let c : ℂ := ⟨2, t⟩
  let K : ℝ := 2 + |t|
  let B : ℝ := 900 * (q : ℝ) * K
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.succ_le_of_lt q.pos_of_neZero
  have hq0 : 0 < (q : ℝ) := zero_lt_one.trans_le hq1
  have hK2 : 2 ≤ K := le_add_of_nonneg_right (abs_nonneg t)
  have hK1 : 1 ≤ K := by linarith
  have hK0 : 0 < K := zero_lt_one.trans_le hK1
  have hB0 : 0 < B := by
    dsimp only [B]
    positivity
  have hB2 : 2 ≤ B := by
    calc
      (2 : ℝ) ≤ 900 * 1 * 1 := by norm_num
      _ ≤ B := mul_le_mul (mul_le_mul_of_nonneg_left hq1 (by norm_num))
        hK1 zero_le_one (by positivity)
  have hReLower (w : ℂ) (hw : w ∈ closedBall c R) : (1 / 8 : ℝ) ≤ w.re := by
    have hDist := mem_closedBall_iff_norm.mp hw
    have hRe := abs_re_le_norm (w - c)
    rw [sub_re, show c.re = 2 from rfl] at hRe
    have hLower := neg_le_abs (w.re - 2)
    dsimp only [R] at hDist
    linarith
  have hcform : c = (2 : ℂ) + (t : ℂ) * I := by
    apply Complex.ext <;> simp [c, Complex.mul_re, Complex.mul_im]
  have hcnorm : ‖c‖ ≤ K := by
    rw [hcform]
    calc
      _ ≤ ‖(2 : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
      _ = _ := by simp [K, norm_real, Real.norm_eq_abs]
  have hAnchor : (1 / 4 : ℝ) ≤ ‖f c‖ := norm_regularizedL_anchor χ t
  have hf0 : f c ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 4).trans_le hAnchor)
  have hf : AnalyticOnNhd ℂ f (closedBall c R) := (analytic_regularizedL χ).mono (subset_univ _)
  have hfB (w : ℂ) (hw : w ∈ closedBall c (1 * R)) : ‖f w‖ ≤ B * ‖f c‖ := by
    have hwBig := closedBall_subset_closedBall (show (1 : ℝ) * R ≤ R by norm_num [R]) hw
    have hDist := mem_closedBall_iff_norm.mp hwBig
    have hwNorm : 1 + ‖w‖ ≤ 3 * K := by
      dsimp only [R] at hDist
      linarith only [norm_le_norm_sub_add w c, hDist, hcnorm, hK2]
    have hRemainder : ‖DirichletGrowth.remainderMellin χ w‖ ≤ 24 * (q:ℝ) := by
      have hl := hReLower w hwBig
      refine (DirichletGrowth.norm_remainderMellin_le χ (by linarith : 0 < w.re)).trans ?_
      rw [div_le_iff₀ (by linarith)]
      linarith only [mul_le_mul_of_nonneg_left hl hq0.le]
    have hp : ‖poleFactor χ w‖ ≤ 12 * ‖f c‖ := by
      have h : ‖poleFactor χ c‖ ≤ 4 * ‖f c‖ := Growth.factor_bound χ t
      unfold R at hDist
      by_cases hχ : χ = 1
      · simp only [poleFactor,hχ,ite_true] at h ⊢
        rw [show w-1 = (w-c)+(c-1) by ring]
        exact (norm_add_le _ _).trans (by linarith only [h,hAnchor,hDist])
      simp only [poleFactor,hχ,ite_false,norm_one]
      linarith only [hAnchor]
    have he : f w = poleFactor χ w * w * DirichletGrowth.remainderMellin χ w +
        w * DirichletGrowth.charMean χ := by
      have hw0 : 0 < w.re := by linarith [hReLower w hwBig]
      by_cases hχ : χ = 1
      · simp only [f, regularizedL, poleFactor,hχ,ite_true]
        exact DirichletGrowth.LFunctionTrivChar₁_eq_remainderMellin hw0
      simp only [f,regularizedL,poleFactor, hχ, ite_false, DirichletGrowth.charMean_eq,
        mul_zero, add_zero, one_mul]
      exact DirichletGrowth.LFunction_eq_remainderMellin χ hχ hw0
    rw [he]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul]
    have hn : ‖w‖ ≤ 3*K := by linarith only [hwNorm]
    refine (add_le_add (mul_le_mul
      (mul_le_mul hp hn (norm_nonneg _) (by positivity)) hRemainder (norm_nonneg _) (by positivity))
      (mul_le_mul hn (DirichletGrowth.norm_charMean_le_one χ) (norm_nonneg _) (by positivity))).trans ?_
    unfold B
    have hm : 1/4 ≤ q * ‖f c‖ := hAnchor.trans
      (le_mul_of_one_le_left (norm_nonneg _) hq1)
    linarith only [mul_le_mul_of_nonneg_left hm hK0.le,hK0]
  obtain ⟨Z, hZ, hMass, hApprox⟩ := logDeriv_local_disk hR hf hf0 hB2 hfB
  have hρ (ρ : ℂ) (hm : ρ ∈ Z) : ρ.re = 1/2 := by
    change ρ ∈ (↑Z : Set ℂ) at hm
    rw [hZ] at hm
    have hw := closedBall_subset_closedBall (show (9 / 10 : ℝ) * R ≤ R by norm_num [R]) hm.1
    exact regularizedL_zero_line χ (all_of_primitive hg)
      ((by norm_num : (0 : ℝ) < 1 / 8).trans_le (hReLower ρ hw)) hm.2
  let z := Osc.point (gap X) t
  have hr : z.re = 1/2+gap X := by simp [z, Osc.point]
  have hz : z ∈ closedBall c (4/5 * R) := by
    rw [mem_closedBall_iff_norm, show z-c = ((1/2+gap X-2:ℝ):ℂ) by
      apply Complex.ext <;> simp [z,c,Osc.point], norm_real, Real.norm_eq_abs, abs_le]
    dsimp only [R]
    constructor <;> linarith [gap_le hX, gap_pos hX]
  have he := hApprox z hz (regularizedL_ne χ (all_of_primitive hg) (by rw [hr]; linarith [gap_pos hX]))
  let P := ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (z - ρ)
  have hp := Osc.flag_bound χ (show z.re ≤ 3/4 by linarith [gap_le hX])
  have hb := (Real.log_le_log (by norm_num) hB2)
  have hb' : 0 < Real.log B := by linarith [Real.log_two_gt_d9]
  have hP : ‖P‖ ≤ Real.log B * (22 * L X) := by
    refine (norm_sum_le _ _).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right hMass (by linarith : 0 ≤ 22*L X)))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun ρ hm => ?_
    have hden : gap X ≤ ‖z-ρ‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      simp [z,Osc.point,hρ ρ hm]
    have hd : 0 < ‖z-ρ‖ := (gap_pos hX).trans_le hden
    rw [norm_div,Complex.norm_natCast, div_eq_mul_inv,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases le_total ‖ρ-c‖ (162/200*R) with hn | hn
    · have hi := one_div_le_one_div_of_le (gap_pos hX) hden
      rw [one_div, one_div, gap,inv_inv] at hi
      have h1 : ‖ρ-c‖/R ≤ 162/200 := (div_le_iff₀ hR).mpr hn
      linarith only [hi,hL,mul_le_mul_of_nonneg_right h1 (show 0 ≤ L X by linarith)]
    have hz' := mem_closedBall_iff_norm.mp hz
    have hδ : 3/160 ≤ ‖z-ρ‖ := by
      have hh : ‖ρ-c‖ ≤ ‖z-ρ‖ + ‖z-c‖ := by
        rw [norm_sub_rev z ρ]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      unfold R at *
      linarith only [hh,hn,hz']
    have hi := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 3/160) hδ
    rw [one_div, one_div] at hi
    change ρ ∈ (↑Z : Set ℂ) at hm
    rw [hZ] at hm
    have hm' : ‖ρ-c‖/R ≤ 9/10 := (div_le_iff₀ hR).mpr (mem_closedBall_iff_norm.mp hm.1)
    linarith only [hi,hL,mul_le_mul_of_nonneg_right hm' (show 0 ≤ L X by linarith)]
  change ‖-logDeriv f z + principalFlag χ / (z - 1)‖ ≤ 34 * L X * Real.log B
  rw [show -logDeriv f z + principalFlag χ / (z - 1) =
    -(logDeriv f z - P) + principalFlag χ / (z - 1) - P by ring]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) hP).trans ?_)
  rw [norm_neg]
  refine (add_le_add (add_le_add he hp) le_rfl).trans ?_
  dsimp only [R]
  linarith only [mul_le_mul_of_nonneg_right hL hb'.le, hb, Real.log_two_gt_d9]


theorem ramp (hX : 100 ≤ X) (hL : 40 ≤ L X) (t : ℝ) :
    ‖K X t‖ * (1+|t|) * (1+|t|)^(4*gap X) ≤ 4 := by
  let u := 1 + |t|
  let s := (line X : ℂ) + t*Complex.I
  have hx : 0 < X := by linarith
  have hx8 : 8 ≤ X := by linarith
  have hu : 0 < u := by unfold u; positivity
  have hc : (60*X)^(4*gap X) ≤ 15/4 := by
    rw [Real.rpow_def_of_pos (by positivity), show 60*X = 20 * (3*X) by ring,
      Real.log_mul (by norm_num) (by positivity), ← Real.le_log_iff_exp_le (by norm_num)]
    have h20 := Real.log_le_log (by norm_num : (0:ℝ) < 20) (by norm_num : (20:ℝ) ≤ 2^5)
    rw [Real.log_pow] at h20
    have h15 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 15/16)
    rw [show (15:ℝ)/4 = (15/16)*2^2 by norm_num,Real.log_mul (by norm_num : (15:ℝ)/16 ≠ 0) (by norm_num),
      Real.log_pow]
    push_cast at h20 ⊢
    change (Real.log 20 + L X) * (4 * gap X) ≤ _
    unfold gap
    field_simp
    linarith only [h20,hL,Real.log_two_lt_d9,
      mul_le_mul_of_nonneg_right h15 (by linarith : 0 ≤ L X),
      mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le (by linarith : 0 ≤ L X)]
  have hs : s.re = line X := by simp [s]
  have hr : 0 < s.re := by linarith [(line_mem hx8).1]
  have hw := width_ok hx8
  have hn : 0 < ‖s‖ := hr.trans_le (Complex.re_le_norm s)
  have hker : ‖K X t‖ * ‖s‖ ≤ 101/100 := by
    refine ((le_div_iff₀ hn).mp (Perron.norm_kernel_le (by norm_num) hw.1 hr)).trans ?_
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith [hw.1] : 1 ≤ 1+width X)
      (by linarith [(line_mem hx8).2] : s.re ≤ 1)).trans ?_
    rw [Real.rpow_one, width, ← one_div]
    linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 400)
      (by linarith : 400 ≤ 4*X)]
  change ‖K X t‖ * u * u^(4*gap X) ≤ _
  have hgap : 0 ≤ 4*gap X := by linarith [gap_pos hx8]
  by_cases hu' : u ≤ 21
  · have hp : (21:ℝ)^(4*gap X) ≤ 6/5 := by
      rw [Real.rpow_def_of_pos (by norm_num), ← Real.le_log_iff_exp_le (by norm_num)]
      have hh := Real.log_le_log (by norm_num : (0:ℝ) < 21) (by norm_num : (21:ℝ) ≤ 2^5)
      rw [Real.log_pow] at hh
      push_cast at hh
      unfold gap
      field_simp
      linarith only [hh,hL,Real.log_two_lt_d9,
        mul_le_mul_of_nonneg_right
          (Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 6/5)) (by linarith : 0 ≤ L X)]
    have hu3 : u ≤ 3*‖s‖ := (denom hx8 t).1
    exact (mul_le_mul (show ‖K X t‖ * u ≤ 31/10 by
      linarith only [hker,mul_le_mul_of_nonneg_left hu3 (norm_nonneg (K X t))])
      ((Real.rpow_le_rpow hu.le hu' hgap).trans hp) (by positivity) (by norm_num)).trans (by norm_num)
  by_cases h : u ≤ 60*X
  · have hpow := (Real.rpow_le_rpow hu.le h hgap).trans hc
    have hi := Complex.abs_im_le_norm s
    rw [show s.im = t by simp [s]] at hi
    have hu3 : u ≤ 21/20*‖s‖ := by unfold u at *; linarith
    exact (mul_le_mul (show ‖K X t‖ * u ≤ 16/15 by
      linarith only [hker,mul_le_mul_of_nonneg_left hu3 (norm_nonneg (K X t))])
      hpow (by positivity) (by norm_num)).trans (by norm_num)
  have hv : 1 ≤ u/(60*X) := (one_le_div (by positivity)).mpr (le_of_not_ge h)
  have hpow : u^(4*gap X) ≤ 15/4 * (u/(60*X)) := by
    calc
      _ = (60*X)^(4*gap X) * (u/(60*X))^(4*gap X) := by
        rw [← Real.mul_rpow (by positivity) (by positivity), mul_div_cancel₀ _ (by positivity)]
      _ ≤ _ := by
        refine mul_le_mul hc ?_ (by positivity) (by norm_num)
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hv (by linarith [gap_eighth hx8] : 4*gap X ≤ 1)
  refine (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ ‖K X t‖ * u)).trans ?_
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  have hi : |t| ≤ ‖s‖ := by simpa only [show s.im = t by simp [s]] using Complex.abs_im_le_norm s
  have hi' : |t| ≤ ‖s+1‖ := by
    simpa only [show (s+1).im = t by simp [s]] using Complex.abs_im_le_norm (s+1)
  have htail : ‖K X t‖ * (width X * ‖s‖ * ‖s+1‖) ≤ 5 := by
    have hn' : 0 < ‖s+1‖ := by linarith [hu', show u = 1 + |t| from rfl]
    refine ((le_div_iff₀ (mul_pos (mul_pos hw.1 hn) hn')).mp
      (Perron.norm_kernel_le_tail (by norm_num) hw.1)).trans ?_
    rw [Real.one_rpow]
    have hk := Real.rpow_le_rpow_of_exponent_le (by linarith [hw.1] : 1 ≤ 1+width X)
      (by linarith [(line_mem hx8).2] : s.re+1 ≤ 2)
    rw [Real.rpow_two] at hk
    nlinarith only [hk, hw.1, hw.2]
  have hmul : ‖K X t‖ * u * u ≤ 30*X := by
    calc
      _ ≤ ‖K X t‖ * (11/10*‖s‖) * (11/10*‖s+1‖) := by
        gcongr <;> linarith [show u = 1+|t| from rfl]
      _ = ‖K X t‖ * (width X * ‖s‖ * ‖s+1‖) * (121/25*X) := by
        unfold width; field_simp; ring
      _ ≤ 5 * (121/25*X) := by gcongr
      _ ≤ _ := by linarith
  linarith only [hmul,hx]


/-- Separate logarithms for the integration scale and the original level. -/
theorem spectrum (hg : PrimitiveGRH) (χ : DirichletCharacter ℂ q)
    (hX : 100 ≤ X) (hL : 40 ≤ L X) {Z : ℝ} (hz : X ≤ Z) (hq : (q:ℝ) ≤ Z^2) (t : ℝ) :
    ‖spec X (B χ X) t‖ ≤ (550 * L X * L Z) * tailWeight (3 * gap X) t := by
  let u := 1 + |t|
  have hu : 0 < u := by unfold u; positivity
  have hx : 8 ≤ X := by linarith
  have hz' : 0 < Z := by linarith
  have hzx : L X ≤ L Z := Real.log_le_log (by linarith) (by linarith : 3*X ≤ 3*Z)
  have hp : 1 ≤ u^(gap X) := Real.one_le_rpow
    (le_add_of_nonneg_right (abs_nonneg t)) (gap_pos hx).le
  have ht := Real.log_le_sub_one_of_pos (show 0 < u^(gap X)/(5/2) by positivity)
  rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hu] at ht
  have hv : Real.log u ≤ 8/5 * L Z * u^(gap X) := by
    have h5 : Real.log (5/2) ≤ 1 := (Real.log_le_iff_le_exp (by norm_num)).mpr
      (by linarith [Real.exp_one_gt_d9])
    have ha : gap X * Real.log u ≤ u^(gap X)/(5/2) := by linarith
    rw [gap,inv_mul_le_iff₀ (by linarith)] at ha
    unfold gap at hp ⊢
    linarith only [ha, mul_le_mul_of_nonneg_right hzx (by linarith : 0 ≤ u^((4*L X)⁻¹))]
  have hh : Real.log (900 * (q:ℝ) * (2+|t|)) ≤ 4*L Z*u^(gap X) := by
    have hpos : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_neZero q
    have he : 900 * (q:ℝ) * (2+|t|) ≤ 2^8 * (3*Z)^2 * u := by
      calc
        _ ≤ 900 * Z^2 * (2*u) := by gcongr; unfold u; linarith [abs_nonneg t]
        _ ≤ _ := by linarith only [show 0 ≤ Z^2*u by positivity]
    refine (Real.log_le_log (by positivity) he).trans ?_
    rw [Real.log_mul (by positivity) hu.ne', Real.log_mul (by norm_num) (by positivity),
      Real.log_pow,Real.log_pow]
    push_cast
    change 8 * Real.log 2 + 2 * L Z + Real.log u ≤ _
    linarith only [hv,hL,hzx, Real.log_two_lt_d9,
      le_mul_of_one_le_right (show 0 ≤ L Z by linarith) hp]
  have hb := (disk_bound hg χ hx hL t).trans (mul_le_mul_of_nonneg_left hh (by linarith))
  have hm : 0 ≤ L X * L Z := mul_nonneg (by linarith) (by linarith)
  rw [spec, norm_mul, tailWeight, show -1-3*gap X = -(1+3*gap X) by ring,
    Real.rpow_neg hu.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  change ‖B χ X t‖ * ‖K X t‖ * u^(1+3*gap X) ≤ _
  calc
    _ ≤ 34 * L X * (4 * L Z * u^(gap X)) * ‖K X t‖ * u^(1+3*gap X) := by gcongr
    _ = 136 * (L X * L Z) * (‖K X t‖ * u * u^(4*gap X)) := by
      rw [Real.rpow_add hu, Real.rpow_one, show 4*gap X = gap X+3*gap X by ring,
        Real.rpow_add hu]; ring
    _ ≤ 136 * (L X * L Z) * 4 := mul_le_mul_of_nonneg_left (ramp hX hL t) (by positivity)
    _ ≤ _ := by linarith only [hm]

end
end GRHSynthesisV2.MV
