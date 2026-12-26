module

/- Adapted from GRHSynthesis.TernarySpectrum, GRHPillars.OscLocalDisk
   and OscLocal (Apache-2.0). The latter adapt CoLocal from GrhWindowsShort.lean,
   Goldbach PR #43, dingpengcheng323-droid (Apache-2.0). -/
public import GRHSynthesis.TernarySpectrum
public import GRHApplications.SmoothRamp

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHSynthesisV2.RootSieve
noncomputable section
set_option maxHeartbeats 1500000
open GRHPillars GRHPillars.Sharp GRHPillars.Contour MeasureTheory Set Metric
open scoped Classical
open GRHCanon.Ternary (logDeriv_local_disk)
open Osc (point flag_bound)

variable {X : ℝ} {q : ℕ} [NeZero q]

def height (q : ℕ) (a : ℝ) := Real.log (2000 * (q:ℝ) * (2 + |a|))

theorem height_one (q : ℕ) [NeZero q] (a : ℝ) : 1 ≤ height q a := by
  have hq0 : 0 < (q:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_neZero q)
  refine (logHeight_ge_one q a).trans (Real.log_le_log (by positivity) ?_)
  gcongr
  norm_num

open Complex in
/-- The slightly larger disk lets the same zero set serve an entire segment
of the contour. -/
theorem segment_disk (hg : PrimitiveGRH) (χ : DirichletCharacter ℂ q)
    (t : ℝ) : ∃ (Z : Finset ℂ) (m : ℂ → ℕ),
    (∀ ρ ∈ Z, ρ.re = 1/2) ∧
    (∑ ρ ∈ Z, (m ρ : ℝ)) ≤ 10 * height q t ∧
    ∀ d u : ℝ, 0 < d → d ≤ 1/8 → |u-t| ≤ 1/4 →
      ‖contourLog χ (point d u) + ∑ ρ ∈ Z, (m ρ : ℂ) / (point d u - ρ)‖ ≤
        410 * height q t := by
  let R : ℝ := 31 / 16
  have hR : 0 < R := by norm_num [R]
  let f := regularizedL χ
  let c : ℂ := ⟨2, t⟩
  let K : ℝ := 2 + |t|
  let B : ℝ := 2000 * (q : ℝ) * K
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
      (2 : ℝ) ≤ 2000 * 1 * 1 := by norm_num
      _ ≤ B := mul_le_mul (mul_le_mul_of_nonneg_left hq1 (by norm_num))
        hK1 zero_le_one (by positivity)
  have hReLower (w : ℂ) (hw : w ∈ closedBall c R) : (1 / 16 : ℝ) ≤ w.re := by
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
    have hRemainder : ‖DirichletGrowth.remainderMellin χ w‖ ≤ 48 * (q:ℝ) := by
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
  refine ⟨Z,analyticOrderNatAt f,?_,?_,?_⟩
  · intro ρ hρ
    change ρ ∈ (↑Z : Set ℂ) at hρ
    rw [hZ] at hρ
    have hw := closedBall_subset_closedBall (show (9 / 10 : ℝ) * R ≤ R by norm_num [R]) hρ.1
    exact regularizedL_zero_line χ (all_of_primitive hg)
      ((by norm_num : (0 : ℝ) < 1 / 16).trans_le (hReLower ρ hw)) hρ.2
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hMass (by norm_num : (0:ℝ) ≤ 10))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ρ hρ => ?_
    change ρ ∈ (↑Z : Set ℂ) at hρ
    rw [hZ] at hρ
    have hn : ‖ρ-c‖/R ≤ 9/10 := (div_le_iff₀ hR).mpr (mem_closedBall_iff_norm.mp hρ.1)
    linarith only [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt f ρ))]
  intro d u hd hu hut
  let z := point d u
  have hz : z ∈ closedBall c (4/5 * R) := by
    rw [mem_closedBall_iff_norm, ← sq_le_sq₀ (norm_nonneg _) (by positivity), Complex.sq_norm,
      normSq_apply]
    simp [z,c,point,R]
    obtain ⟨h₁,h₂⟩ := abs_le.mp hut
    nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr h₁)]
  have hr : z.re = 1/2+d := by simp [z, point]
  have he := hApprox z hz (regularizedL_ne χ (all_of_primitive hg) (by rw [hr]; linarith))
  let P := ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (z - ρ)
  have hp := flag_bound χ (show z.re ≤ 3/4 by linarith)
  have hL : 1 ≤ Real.log B := height_one q t
  change ‖-logDeriv f z + principalFlag χ / (z - 1) + P‖ ≤ 410 * Real.log B
  rw [show -logDeriv f z + principalFlag χ / (z - 1) + P =
      -(logDeriv f z - P) + principalFlag χ / (z - 1) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  refine (add_le_add he hp).trans ?_
  dsimp only [R]
  linarith only [hL]

theorem gap_small (hL : 12 ≤ L X) : gap X ≤ 1/48 := by
  rw [gap, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

theorem shifted (hg : PrimitiveGRH) (χ : DirichletCharacter ℂ q) (hX : 8 ≤ X)
    (hL : 12 ≤ L X) {t a : ℝ} (ht : t ∈ Icc (a-1/8) (a+1/8)) :
    ‖B χ X (t+gap X)‖ * gap X ≤ 19 * height q a := by
  obtain ⟨Z,m,hZ,hm,he⟩ := segment_disk hg χ a
  have hd := gap_pos hX
  have hu := gap_eighth hX
  have hs := gap_small hL
  have ha := height_one q a
  have h := he (gap X) (t+gap X) hd hu (abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩)
  let z := point (gap X) (t + gap X)
  let P := ∑ ρ ∈ Z, (m ρ : ℂ)/(z-ρ)
  have hP : ‖P‖ * gap X ≤ 10 * height q a := by
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) hd.le).trans (le_trans ?_ hm)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun ρ hρ => ?_
    have hden : gap X ≤ ‖z-ρ‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      simp [z,point,hZ ρ hρ]
    rw [norm_div,Complex.norm_natCast,div_mul_eq_mul_div,div_le_iff₀ (hd.trans_le hden)]
    exact mul_le_mul_of_nonneg_left hden (by positivity)
  have he' : ‖B χ X (t+gap X) + P‖ ≤ 410 * height q a := h
  have hl := (norm_sub_le (B χ X (t+gap X)+P) P).trans (add_le_add he' le_rfl)
  rw [add_sub_cancel_right] at hl
  linarith only [mul_le_mul_of_nonneg_right hl hd.le, hP,ha,
    mul_le_mul_of_nonneg_left hs (show 0 ≤ height q a by linarith)]

theorem segment_variation (hg : PrimitiveGRH) (χ : DirichletCharacter ℂ q)
    (hX : 8 ≤ X) (a : ℝ) :
    (∫ t in Icc (a-1/8) (a+1/8), ‖B χ X (t+gap X) - B χ X t‖) ≤
      270 * height q a := by
  obtain ⟨Z,m,hZ,hm,he⟩ := segment_disk hg χ a
  have hd := gap_pos hX
  have hu := gap_eighth hX
  have hc := cont_B hg χ hX
  have hct : Continuous (fun t : ℝ => ‖B χ X (t+gap X) - B χ X t‖) :=
    ((hc.comp (continuous_id.add continuous_const)).sub hc).norm
  refine (Osc.integrate hd a (410 * height q a) Z m hct ?_).trans ?_
  · intro t ht
    have h1 := he (gap X) (t+gap X) hd hu (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have h2 := he (gap X) t hd hu (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    rw [two_mul]
    refine (Osc.errors _ _ _ _).trans (add_le_add (add_le_add h1 h2) ?_)
    rw [← Finset.sum_sub_distrib]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ => Osc.pole hd t (hZ ρ hρ) _)
  · have ha := height_one q a
    have hπ : 2 * Real.pi ≤ 13/2 := by linarith [Real.pi_lt_d2]
    linarith only [mul_le_mul hm hπ (by positivity) (by linarith)]

end
end GRHSynthesisV2.RootSieve
