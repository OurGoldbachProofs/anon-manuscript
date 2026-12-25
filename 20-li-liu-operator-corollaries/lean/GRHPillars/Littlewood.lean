module

/- Ported from GRHClassical (Apache-2.0) with new module paths and namespace. -/

public import GRHPillars.LogAnnulus

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars.Zeta
noncomputable section
open Complex Filter MeasureTheory Set Metric
open scoped Topology Classical

open Contour

def anchor (t : ℝ) : ℂ := ⟨2,t⟩
def F := DirichletCharacter.LFunctionTrivChar₁ 1

theorem right_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ s : ℂ, 3/2 ≤ s.re →
      ‖DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s‖ ≤ B := by
  let g : ℕ → ℝ := fun n => 1 / (n:ℝ) ^ (3/2 : ℝ)
  have hg : Summable g := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have hgn (n : ℕ) : 0 ≤ g n := by unfold g; positivity
  refine ⟨1 + ∑' n, g n, add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg hgn), ?_⟩
  intro s hs
  let χ : DirichletCharacter ℂ 1 := 1
  let a : ℕ → ℂ := fun n => χ (n : ZMod 1)
  have hh : 1 < s.re := by linarith
  have ht : Summable (LSeries.term a s) := χ.LSeriesSummable_of_one_lt_re hh
  rw [DirichletCharacter.LFunction_eq_LSeries _ hh]
  refine (norm_tsum_le_tsum_norm ht.norm).trans
    ((ht.norm.tsum_le_tsum ?_ hg).trans (le_add_of_nonneg_left zero_le_one))
  intro n
  rw [LSeries.norm_term_eq]
  split
  · exact hgn _
  · rename_i hn
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    exact div_le_div₀ zero_le_one (χ.norm_le_one _) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hn1 hs)

theorem anchor_est (t : ℝ) :
    1 ≤ ‖anchor t - 1‖ ∧ ‖anchor t - 1‖ ≤ 4 * ‖F (anchor t)‖ := by
  have ht : anchor t ≠ 1 := by intro e; have := congrArg re e; norm_num [anchor] at this
  constructor
  · have h := re_le_norm (anchor t - 1)
    simp only [sub_re, anchor, one_re] at h
    linarith!
  · rw [F, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne ht, norm_mul]
    have h := one_fourth_le_norm_LFunction_anchor (1 : DirichletCharacter ℂ 1) t
    change 1/4 ≤ ‖DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (anchor t)‖ at h
    linarith only [mul_le_mul_of_nonneg_left h (norm_nonneg (anchor t - 1))]

theorem inner_growth :
    ∃ M : ℝ, 0 < M ∧ ∀ (t : ℝ) (z : ℂ), ‖z‖ < 1/2 →
      ‖F (anchor t + z)‖ ≤ M * ‖F (anchor t)‖ := by
  obtain ⟨B,hB,h⟩ := right_bound
  refine ⟨8 * B, by positivity, ?_⟩
  intro t z hz
  have hs : 3/2 ≤ (anchor t + z).re := by
    simp only [add_re, anchor]
    linarith [neg_le_abs z.re, abs_re_le_norm z]
  have hs1 : anchor t + z ≠ 1 := by intro e; norm_num [e] at hs
  obtain ⟨ha,hb⟩ := anchor_est t
  have hsz : ‖anchor t + z - 1‖ ≤ 8 * ‖F (anchor t)‖ := by
    rw [add_sub_right_comm]
    exact (norm_add_le _ _).trans (by linarith)
  unfold F at *
  rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1, norm_mul]
  exact (mul_le_mul hsz (h _ hs) (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem outer_growth (t : ℝ) (z : ℂ) (hz : ‖z‖ < 3/2) :
    ‖F (anchor t + z)‖ ≤ 900 * (2 + |t|)^2 * ‖F (anchor t)‖ := by
  have hs : 1/8 ≤ (anchor t + z).re := by
    simp only [add_re, anchor]
    linarith [neg_le_abs z.re, abs_re_le_norm z]
  have hg : ‖F (anchor t + z)‖ ≤ 25 * (1 + ‖anchor t + z‖)^2 := by
    simpa [F] using DirichletGrowth.norm_regularizedLFunction_le
      (1 : DirichletCharacter ℂ 1) hs
  have hnorm : ‖anchor t‖ ≤ 2 + |t| := by
    rw [show anchor t = 2 + (t:ℂ)*I by apply Complex.ext <;> simp [anchor]]
    exact (norm_add_le _ _).trans_eq (by simp [norm_real, Real.norm_eq_abs])
  have ha : (1:ℝ)/4 ≤ ‖F (anchor t)‖ := by linarith [(anchor_est t).1, (anchor_est t).2]
  calc
    _ ≤ 25 * (1 + ‖anchor t + z‖)^2 := hg
    _ ≤ 25 * (3*(2+|t|))^2 := by gcongr; linarith [norm_add_le (anchor t) z, abs_nonneg t]
    _ = 900 * (2+|t|)^2 * (1/4) := by ring
    _ ≤ _ := by gcongr

theorem log_comparison {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {M : ℝ} (h : a ≤ M*b) :
    Real.log a - Real.log b ≤ Real.log M := by
  rw [← Real.log_div ha.ne' hb.ne']
  exact Real.log_le_log (by positivity) ((div_le_iff₀ hb).mpr h)

theorem zero_free_disk (hg : PrimitiveGRH) (t : ℝ) (z : ℂ) (hz : ‖z‖ < 3/2) :
    F (anchor t + z) ≠ 0 := by
  have hs : 1/2 < (anchor t + z).re := by
    simp only [add_re, anchor]
    linarith [neg_le_abs z.re, abs_re_le_norm z]
  simpa [regularizedL,F] using regularizedL_ne (1 : DirichletCharacter ℂ 1)
    (all_of_primitive hg) hs

/-- Uniformly in t, the real part of the normalized logarithm is bounded on the
inner disk and grows at most logarithmically on the full zero-free disk. -/
theorem disk_log (hg : PrimitiveGRH) :
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, ∃ J : ℂ → ℂ, J 0 = 0 ∧
      DifferentiableOn ℂ J (ball 0 (3/2)) ∧
      (∀ z : ℂ, ‖z‖ < 1/2 → (J z).re ≤ M) ∧
      (∀ z : ℂ, ‖z‖ < 3/2 → (J z).re ≤ 20*Real.log (2+|t|)) ∧
      ∀ z : ℂ, ‖z‖ < 3/2 →
        (J z).re = Real.log ‖F (anchor t+z)‖ - Real.log ‖F (anchor t)‖ := by
  obtain ⟨M,hM,h⟩ := inner_growth
  refine ⟨M,hM,fun t => ?_⟩
  let g := fun z : ℂ => F (anchor t+z)
  have hd : AnalyticOnNhd ℂ g (ball 0 (3/2)) := by
    intro z _
    exact ((DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).analyticAt
      (anchor t + z)).comp (analyticAt_const.add analyticAt_id)
  obtain ⟨J,hJ0,hJd,hJ⟩ := DiskLog.exists_normalizedLog_on_ball
    (by norm_num : (0:ℝ) < 3/2) hd fun z hz => zero_free_disk hg t z (mem_ball_zero_iff.mp hz)
  have hj (z : ℂ) (hz : ‖z‖ < 3/2) :
      (J z).re = Real.log ‖F (anchor t+z)‖ - Real.log ‖F (anchor t)‖ := by
    simpa only [g, add_zero] using hJ z (mem_ball_zero_iff.mpr hz)
  have ht : 0 < ‖F (anchor t)‖ := by linarith [(anchor_est t).1,(anchor_est t).2]
  refine ⟨J,hJ0,fun z hz => (hJd z hz).differentiableAt.differentiableWithinAt,?_,?_,hj⟩
  · intro z hz
    rw [hj z (by linarith)]
    exact (log_comparison (norm_pos_iff.mpr (zero_free_disk hg t z (by linarith))) ht
      (h t z hz)).trans (by linarith [Real.log_le_sub_one_of_pos hM])
  · intro z hz
    rw [hj z hz]
    refine (log_comparison (norm_pos_iff.mpr (zero_free_disk hg t z hz)) ht
      (outer_growth t z hz)).trans ?_
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have hk := Real.log_le_log (by norm_num : (0:ℝ) < 900) (by norm_num : (900:ℝ) ≤ 2^10)
    rw [Real.log_pow] at hk
    push_cast at *
    linarith [Real.log_le_log (by norm_num : (0:ℝ) < 2) (by linarith [abs_nonneg t] :
      (2:ℝ) ≤ 2 + |t|), Real.log_two_gt_d9]

/-- Compare with the anchor before exponentiation, cancelling its linear growth. -/
theorem reciprocal_est {s : ℂ} (hs : 1/2 < s.re) (hs' : s.re ≤ 2)
    (h : F s ≠ 0) (B : ℝ)
    (hlog : Real.log ‖F (anchor s.im)‖ - Real.log ‖F s‖ ≤ B) :
    ‖reciprocal s‖ ≤ 4 * Real.exp B := by
  have hn : ‖s - 1‖ ≤ ‖anchor s.im - 1‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, one_re, one_im, anchor]
    nlinarith
  have ht : 0 < ‖F (anchor s.im)‖ := by linarith [(anchor_est s.im).1,(anchor_est s.im).2]
  have hp := norm_pos_iff.mpr h
  have hr := Real.exp_le_exp.mpr hlog
  rw [Real.exp_sub, Real.exp_log ht, Real.exp_log hp] at hr
  change ‖(s - 1) / F s‖ ≤ _
  rw [norm_div]
  exact (div_le_div_of_nonneg_right (hn.trans (anchor_est s.im).2) hp.le).trans
    (by rw [mul_div_assoc]; gcongr)

end
end GRHPillars.Zeta

namespace GRHPillars
open Complex Zeta

theorem littlewood (hg : PrimitiveGRH) : Littlewood := by
  intro c ε hc hc' he
  obtain ⟨M,hM,h⟩ := disk_log hg
  obtain ⟨D,hd⟩ := small_log (by linarith : 1 ≤ 2 - c) (by linarith) he hM
  refine ⟨4 * Real.exp D, by positivity, ?_⟩
  intro s hs hs'
  let z : ℂ := s - anchor s.im
  have hz : ‖z‖ ≤ 2 - c := by
    rw [show z = ((s.re - 2 : ℝ) : ℂ) by apply Complex.ext <;> simp [z,anchor],
      norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith)]
    linarith
  have hz' : ‖z‖ < 3/2 := by linarith
  have heq : anchor s.im + z = s := add_sub_cancel _ _
  obtain ⟨J,h0,hj,hi,ho,he'⟩ := h s.im
  have ht := Real.log_pos (by linarith [abs_nonneg s.im] : (1:ℝ) < 2+|s.im|)
  have hb := hd J _ ht h0 hj hi ho z hz
  have hu := he' z hz'
  rw [heq] at hu
  have hf := zero_free_disk hg s.im z hz'
  rw [heq] at hf
  rw [Real.rpow_def_of_pos (by positivity : 0 < 2+|s.im|), mul_assoc, ← Real.exp_add]
  exact reciprocal_est (hc.trans_le hs) hs' hf _ (by linarith [neg_le_abs (J z).re,abs_re_le_norm (J z)])

end GRHPillars
