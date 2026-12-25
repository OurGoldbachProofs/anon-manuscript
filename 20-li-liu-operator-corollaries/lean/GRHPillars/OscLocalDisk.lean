module

/- Ported from GRHClassical (Apache-2.0) with new module paths and namespace. -/

public import GRHPillars.CoLocal
public import GRHPillars.CoStrip

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/- The disk and growth estimates follow CoLocal, adapted from GrhWindowsShort.lean
   (Goldbach PR #43, Apache-2.0, dingpengcheng323-droid). Here we retain the same
   zeros over a whole vertical segment instead of taking a pointwise majorant. -/

namespace GRHPillars.Contour.Osc

open Complex Metric Set
noncomputable section

def point (d t : ℝ) : ℂ := ((1/2 + d : ℝ) : ℂ) + t * I

theorem inside {d t a : ℝ} (hd : 0 < d) (hu : d ≤ 1/8) (ht : |t-a| ≤ 1/4) :
    point d t ∈ closedBall (⟨2,a⟩ : ℂ) (83 / 100 * (15 / 8)) := by
  rw [mem_closedBall_iff_norm, ← sq_le_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm,
    normSq_apply]
  simp [point]
  obtain ⟨h₁,h₂⟩ := abs_le.mp ht
  nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr h₁)]

theorem flag_bound {q : ℕ} (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : z.re ≤ 3/4) :
    ‖principalFlag χ / (z - 1)‖ ≤ 4 := by
  have hf : ‖principalFlag χ‖ ≤ 1 := by
    unfold principalFlag
    split <;> simp
  have hs : 1/4 ≤ ‖z - 1‖ := by
    rw [norm_sub_rev]
    refine le_trans ?_ (re_le_norm _)
    rw [sub_re, one_re]
    linarith
  rw [norm_div]
  exact (div_le_div_of_nonneg_right hf (norm_nonneg _)).trans
    ((one_div_le_one_div_of_le (by norm_num) hs).trans (by norm_num))

def countConstant : ℝ := 13 / Real.log (12/11)
def errorConstant : ℝ := 13 * (130200 / (15/8)) + 4

theorem disk (hg : GRH) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) : ∃ (Z : Finset ℂ) (m : ℂ → ℕ),
    (∀ ρ ∈ Z, ρ.re = 1/2) ∧
    (∑ ρ ∈ Z, (m ρ : ℝ)) ≤ countConstant * logHeight q t ∧
    ∀ d u : ℝ, 0 < d → d ≤ 1/8 → |u-t| ≤ 1/4 →
      ‖contourLog χ (point d u) + ∑ ρ ∈ Z, (m ρ : ℂ) / (point d u - ρ)‖ ≤
        errorConstant * logHeight q t := by
  let R : ℝ := 15 / 8
  have hR : 0 < R := by norm_num [R]
  let f := regularizedL χ
  let c : ℂ := ⟨2, t⟩
  let K : ℝ := 2 + |t|
  let B : ℝ := 900 * (q : ℝ) * K ^ 2
  let L : ℝ := Real.log (2 * (q : ℝ) * K)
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
        (one_le_pow₀ hK1) zero_le_one (by positivity)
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
  have hfB (w : ℂ) (hw : w ∈ closedBall c (24 / 25 * R)) : ‖f w‖ ≤ B * ‖f c‖ := by
    have hwBig := closedBall_subset_closedBall (show (24 / 25 : ℝ) * R ≤ R by norm_num [R]) hw
    have hDist := mem_closedBall_iff_norm.mp hwBig
    have hwNorm : 1 + ‖w‖ ≤ 3 * K := by
      dsimp only [R] at hDist
      linarith only [norm_le_norm_sub_add w c, hDist, hcnorm, hK2]
    have hGrowth : ‖f w‖ ≤ 25 * (q : ℝ) * (1 + ‖w‖) ^ 2 := by
      have hRaw := DirichletGrowth.norm_regularizedLFunction_le χ (hReLower w hwBig)
      by_cases hχ : χ = 1 <;> simpa [f, regularizedL, hχ] using hRaw
    calc
      _ ≤ 25 * (q : ℝ) * (1 + ‖w‖) ^ 2 := hGrowth
      _ ≤ 25 * (q : ℝ) * (3 * K) ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hwNorm 2) (by positivity)
      _ = B * (1 / 4 : ℝ) := by
        dsimp only [B]
        ring
      _ ≤ B * ‖f c‖ := mul_le_mul_of_nonneg_left hAnchor hB0.le
  have hLFormula : L = Real.log 2 + Real.log (q : ℝ) + Real.log K := by
    dsimp only [L]
    rw [Real.log_mul (by positivity) hK0.ne', Real.log_mul (by norm_num) hq0.ne']
  have hBLFormula : Real.log B = Real.log 900 + Real.log (q : ℝ) + 2 * Real.log K := by
    dsimp only [B]
    rw [Real.log_mul (by positivity) (pow_ne_zero _ hK0.ne'),
      Real.log_mul (by norm_num) hq0.ne', Real.log_pow]
    norm_num
  have hLog900 : Real.log 900 ≤ 10 * Real.log 2 := by
    calc
      _ ≤ Real.log ((2 : ℝ) ^ (10 : ℕ)) := Real.log_le_log (by norm_num) (by norm_num)
      _ = _ := by
        rw [Real.log_pow]
        norm_num
  have hScaleLog : Real.log B ≤ 13 * L := by
    rw [hBLFormula, hLFormula]
    linarith only [hLog900, Real.log_nonneg hq1, Real.log_nonneg hK1,
      Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  obtain ⟨Z, hZ, hMass, hApprox⟩ :=
    DiskLog.logDeriv_local_disk hR hf hf0 hB2 hfB
  refine ⟨Z, analyticOrderNatAt f, ?_, ?_, ?_⟩
  · intro ρ hρ
    have hm : ρ ∈ (↑Z : Set ℂ) := hρ
    rw [hZ] at hm
    have hw := closedBall_subset_closedBall (show (22 / 25 : ℝ) * R ≤ R by norm_num [R])
      hm.1
    exact regularizedL_zero_line χ hg
      ((by norm_num : (0 : ℝ) < 1 / 8).trans_le (hReLower ρ hw)) hm.2
  · refine hMass.trans ?_
    have hpos := Real.log_pos (show (1:ℝ) < 12/11 by norm_num)
    exact (div_le_div_of_nonneg_right hScaleLog hpos.le).trans_eq (by
      change 13 * L / _ = countConstant * L
      unfold countConstant
      ring)
  intro d u hd hu hut
  let z := point d u
  have hr : z.re = 1/2+d := by simp [z, point]
  have he := hApprox z (inside hd hu hut)
    (regularizedL_ne χ hg (by rw [hr]; linarith))
  let P := ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (z - ρ)
  have hp := flag_bound χ (show z.re ≤ 3/4 by linarith)
  have hL : 1 ≤ L := logHeight_ge_one q t
  change ‖-logDeriv f z + principalFlag χ / (z - 1) + P‖ ≤ errorConstant * L
  rw [show -logDeriv f z + principalFlag χ / (z - 1) + P =
      -(logDeriv f z - P) + principalFlag χ / (z - 1) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  refine (add_le_add he hp).trans ?_
  unfold errorConstant
  dsimp only [R]
  linarith only [hScaleLog, hL]

end
end GRHPillars.Contour.Osc
