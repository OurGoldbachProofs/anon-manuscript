module

/- Adapted from GRHCanon.TernarySpectrum (Apache-2.0).
   Adapts the growth and kernel estimates of GRHPillars.OscLocalDisk and
   GRHDeepExt.GoldbachSpectrum (Apache-2.0). Use the reflected factors
   and bound the differentiated and undifferentiated bands separately. -/
public import GRHCanon.TernarySpectrum
public import GRHPillars.Reciprocal
public import GRHDeepExt.GoldbachSpectrum

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHSynthesis.Ternary
noncomputable section
set_option maxHeartbeats 1500000
open GRHPillars GRHPillars.Sharp GRHPillars.Contour MeasureTheory Set Metric
open scoped Classical
open GRHCanon.Ternary (logDeriv_local_disk kernel)

variable {X : ℝ} {q : ℕ} [NeZero q]

open Complex in
theorem disk_bound (hg : PrimitiveGRH) (χ : DirichletCharacter ℂ q)
    (hX : 8 ≤ X) (hL : 72 ≤ L X) (t : ℝ) :
    ‖B χ X t‖ ≤ 27 * L X * Real.log (900 * (q:ℝ) * (2 + |t|)) := by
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
  have hP : ‖P‖ ≤ Real.log B * (21 * L X) := by
    refine (norm_sum_le _ _).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right hMass (by linarith : 0 ≤ 21*L X)))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun ρ hm => ?_
    have hden : gap X ≤ ‖z-ρ‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      simp [z,Osc.point,hρ ρ hm]
    have hd : 0 < ‖z-ρ‖ := (gap_pos hX).trans_le hden
    rw [norm_div,Complex.norm_natCast, div_eq_mul_inv,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases le_total ‖ρ-c‖ (161/200*R) with hn | hn
    · have hi := one_div_le_one_div_of_le (gap_pos hX) hden
      rw [one_div, one_div, gap,inv_inv] at hi
      have h1 : ‖ρ-c‖/R ≤ 161/200 := (div_le_iff₀ hR).mpr hn
      linarith only [hi,hL,mul_le_mul_of_nonneg_right h1 (show 0 ≤ L X by linarith)]
    have hz' := mem_closedBall_iff_norm.mp hz
    have hδ : 3/320 ≤ ‖z-ρ‖ := by
      have hh : ‖ρ-c‖ ≤ ‖z-ρ‖ + ‖z-c‖ := by
        rw [norm_sub_rev z ρ]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      unfold R at *
      linarith only [hh,hn,hz']
    have hi := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 3/320) hδ
    rw [one_div, one_div] at hi
    change ρ ∈ (↑Z : Set ℂ) at hm
    rw [hZ] at hm
    have hm' : ‖ρ-c‖/R ≤ 9/10 := (div_le_iff₀ hR).mpr (mem_closedBall_iff_norm.mp hm.1)
    linarith only [hi,hL,mul_le_mul_of_nonneg_right hm' (show 0 ≤ L X by linarith)]
  change ‖-logDeriv f z + principalFlag χ / (z - 1)‖ ≤ 27 * L X * Real.log B
  rw [show -logDeriv f z + principalFlag χ / (z - 1) =
    -(logDeriv f z - P) + principalFlag χ / (z - 1) - P by ring]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) hP).trans ?_)
  rw [norm_neg]
  refine (add_le_add (add_le_add he hp) le_rfl).trans ?_
  dsimp only [R]
  linarith only [mul_le_mul_of_nonneg_right hL hb'.le, hb, Real.log_two_gt_d9]


theorem low_spectrum (hg : PrimitiveGRH) (χ : DirichletCharacter ℂ q)
    (hX : 100 ≤ X) (hL : 72 ≤ L X) (t : ℝ)
    (ht : ((q:ℝ) * (2+|t|))^2 ≤ 1000 * X) :
    ‖Me.mult (line X) (spec X (B χ X)) t‖ ≤ 18 * L X^2 := by
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_neZero q
  have hx : 0 < X := by linarith
  have hl : Real.log (900 * (q:ℝ) * (2+|t|)) ≤ 64/100 * L X := by
    have he := Real.log_le_log (by positivity) (show (900 * (q:ℝ) * (2+|t|))^2 ≤
      2^29 * (3*X) by linarith only [ht, hx])
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,Real.log_pow] at he
    push_cast at he
    unfold L at *
    linarith only [he, hL, Real.log_two_lt_d9]
  rw [Me.mult, spec, norm_mul, norm_mul, mul_assoc]
  have hb := (disk_bound hg χ (by linarith) hL t).trans
    (mul_le_mul_of_nonneg_left hl (by linarith))
  exact (mul_le_mul hb (kernel hX t) (by positivity) ((norm_nonneg _).trans hb)).trans
    (by linarith only [sq_nonneg (L X)])

theorem middle_spectrum (hg : PrimitiveGRH) (χ : DirichletCharacter ℂ q)
    (hX : 100 ≤ X) (hL : 72 ≤ L X) (t : ℝ)
    (ht : ((q:ℝ) * (2+|t|))^2 ≤ 4096000 * X) :
    ‖Me.mult (line X) (spec X (B χ X)) t‖ ≤ 20 * L X^2 := by
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_neZero q
  have hx : 0 < X := by linarith
  have hl : Real.log (900 * (q:ℝ) * (2+|t|)) ≤ 71/100 * L X := by
    have he := Real.log_le_log (by positivity) (show (900 * (q:ℝ) * (2+|t|))^2 ≤
      2^41 * (3*X) by linarith only [ht, hx])
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,Real.log_pow] at he
    push_cast at he
    unfold L at *
    linarith only [he, hL, Real.log_two_lt_d9]
  rw [Me.mult, spec, norm_mul, norm_mul, mul_assoc]
  have hb := (disk_bound hg χ (by linarith) hL t).trans
    (mul_le_mul_of_nonneg_left hl (by linarith))
  exact (mul_le_mul hb (kernel hX t) (by positivity) ((norm_nonneg _).trans hb)).trans
    (by linarith only [sq_nonneg (L X)])

theorem high_spectrum (hg : PrimitiveGRH) (χ : DirichletCharacter ℂ q)
    (hX : 100 ≤ X) (hL : 72 ≤ L X) (hq : (q:ℝ)^2 ≤ 3*X) (t : ℝ) :
    ‖spec X (B χ X) t‖ * |t| ≤ 46 * L X^2 := by
  let s := (line X : ℂ) + t*Complex.I
  let u := max 1 (|t|/(60*X))
  have hx8 : 8 ≤ X := by linarith
  have hx : 0 < X := by linarith
  have hpos : 0 < L X := by linarith
  have hu : 1 ≤ u := le_max_left _ _
  have hu0 : 0 < u := by linarith
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_neZero q
  have hl : Real.log (900 * (q:ℝ) * (2+|t|)) ≤ 5/3 * L X * u := by
    have ht : 2+|t| ≤ 61 * X * u := by
      have he := (div_le_iff₀ (by positivity : 0 < 60*X)).mp
        (le_max_right 1 (|t|/(60*X)))
      change |t| ≤ u * (60*X) at he
      linarith only [he,hX,le_mul_of_one_le_right hx.le hu]
    have hm : (900 * (q:ℝ) * (2+|t|))^2 ≤ 2^29 * (3*X)^3 * u^2 := by
      calc
        _ ≤ 900^2 * ((q:ℝ)^2) * (61 * X * u)^2 := by
          rw [mul_pow,mul_pow]; gcongr
        _ ≤ 900^2 * (3*X) * (61 * X * u)^2 := by gcongr
        _ ≤ _ := by linarith only [show 0 ≤ X^3*u^2 by positivity]
    have he := Real.log_le_log (by positivity) hm
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at he
    push_cast at he
    have hm' := mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hu)
    unfold L at *
    linarith only [he,Real.log_two_lt_d9,Real.log_le_sub_one_of_pos hu0,hm',hL,hu]
  have hi : |t| ≤ ‖s‖ := by simpa only [show s.im = t by simp [s]] using Complex.abs_im_le_norm s
  have hk : ‖K X t‖ * |t| * u ≤ 101/100 := by
    by_cases ht : |t| ≤ 60*X
    · rw [show u = 1 from max_eq_left ((div_le_one (by positivity)).mpr ht), mul_one]
      exact (mul_le_mul_of_nonneg_left hi (norm_nonneg _)).trans (kernel hX t)
    rw [show u = |t|/(60*X) from max_eq_right ((one_le_div (by positivity)).mpr (le_of_not_ge ht))]
    have hw := width_ok hx8
    have hs : s.re = line X := by simp [s]
    have hn : 0 < ‖s‖ := by linarith
    have hi' : |t| ≤ ‖s+1‖ := by
      simpa only [show (s+1).im = t by simp [s]] using Complex.abs_im_le_norm (s+1)
    have htail : ‖K X t‖ * (width X * ‖s‖ * ‖s+1‖) ≤ 5 := by
      have hn' : 0 < ‖s+1‖ := by linarith [ht,hX]
      refine ((le_div_iff₀ (mul_pos (mul_pos hw.1 hn) hn')).mp
        (Perron.norm_kernel_le_tail (by norm_num) hw.1)).trans ?_
      rw [Real.one_rpow]
      have hk := Real.rpow_le_rpow_of_exponent_le (by linarith [hw.1] : 1 ≤ 1+width X)
        (by linarith [(line_mem hx8).2] : s.re+1 ≤ 2)
      rw [Real.rpow_two] at hk
      nlinarith only [hk, hw.1, hw.2]
    calc
      _ ≤ ‖K X t‖ * ‖s‖ * (‖s+1‖ / (60*X)) := by gcongr
      _ = ‖K X t‖ * (width X * ‖s‖ * ‖s+1‖) * (1/15) := by
        unfold width; field_simp; ring
      _ ≤ 5 * (1/15) := by gcongr
      _ ≤ _ := by norm_num
  have hb := (disk_bound hg χ hx8 hL t).trans
    (mul_le_mul_of_nonneg_left hl (by linarith))
  rw [spec,norm_mul,mul_assoc]
  refine (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ ‖K X t‖ * |t|)).trans ?_
  calc
    _ = (27*5/3)*L X^2 * (‖K X t‖ * |t| * u) := by ring
    _ ≤ (27*5/3)*L X^2 * (101/100) := by gcongr
    _ ≤ _ := by linarith only [sq_nonneg (L X)]

end
end GRHSynthesis.Ternary
