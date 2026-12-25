module

/- Extends the disk and anchor estimates of GRHClassical (Apache-2.0) to all characters. -/

public import GRHPillars.Littlewood

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars
noncomputable section
open Complex Contour Set
open scoped Classical

variable {q : ℕ} [NeZero q]

/-- The factor used to regularize the principal character. -/
def poleFactor (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  if χ = 1 then s - 1 else 1

/-- The holomorphic reciprocal, with a zero at the principal pole. -/
def charInv (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  poleFactor χ s / regularizedL χ s

theorem analyticAt_charInv (hg : PrimitiveGRH) (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1/2 < s.re) : AnalyticAt ℂ (charInv χ) s := by
  have h : AnalyticAt ℂ (poleFactor χ) s := by
    unfold poleFactor
    by_cases hχ : χ = 1
    · simp only [hχ, ite_true]
      exact
        (analyticAt_id.sub analyticAt_const : AnalyticAt ℂ (fun z : ℂ => z - 1) s)
    · simp only [hχ, ite_false]
      exact
        (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) s)
  exact h.div (analytic_regularizedL χ s (mem_univ _))
    (regularizedL_ne χ (all_of_primitive hg) hs)

theorem regularized_eq (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : χ ≠ 1 ∨ s ≠ 1) :
    regularizedL χ s = poleFactor χ s * χ.LFunction s := by
  by_cases h : χ = 1
  · subst χ
    simp only [regularizedL, poleFactor, ite_true, DirichletCharacter.LFunctionTrivChar₁,
      Function.update_of_ne (hs.resolve_left (not_not.mpr rfl))]
  · simp [regularizedL, poleFactor, h]

theorem charInv_eq (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : χ ≠ 1 ∨ s ≠ 1) :
    charInv χ s = (χ.LFunction s)⁻¹ := by
  have hn : poleFactor χ s ≠ 0 := by
    unfold poleFactor
    split
    · rename_i h
      exact sub_ne_zero.mpr (hs.resolve_left (not_not.mpr h))
    · exact one_ne_zero
  rw [charInv, regularized_eq χ hs, ← one_div, ← mul_div_mul_left 1 _ hn, mul_one]

theorem charInv_pole : charInv (1 : DirichletCharacter ℂ q) 1 = 0 := by
  simp [charInv, poleFactor]

namespace Growth
open Zeta Metric
open scoped Topology

/-- An absolute bound independent of the level on the inner disk. -/
theorem right_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), 3/2 ≤ s.re →
      ‖χ.LFunction s‖ ≤ B := by
  let g : ℕ → ℝ := fun n => 1 / (n:ℝ) ^ (3/2 : ℝ)
  have hg : Summable g := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have hgn (n : ℕ) : 0 ≤ g n := by unfold g; positivity
  refine ⟨1 + ∑' n, g n, add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg hgn), ?_⟩
  intro q _ χ s hs
  let a : ℕ → ℂ := fun n => χ (n : ZMod q)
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

/-- The uniform anchor estimate also works throughout the exterior. -/
theorem right_lower
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs₂ : 2 ≤ s.re) :
    (1 / 4 : ℝ) ≤ ‖χ.LFunction s‖ := by
  let term : ℕ → ℂ := LSeries.term (fun n : ℕ ↦ χ (n : ZMod q)) s
  have hs : 1 < s.re := by linarith
  have hTerm : Summable term := χ.LSeriesSummable_of_one_lt_re hs
  have hLFunction : χ.LFunction s = ∑' n : ℕ, term n := χ.LFunction_eq_LSeries hs
  have hTerm01 : (∑ n ∈ Finset.range 2, term n) = 1 := by
    rw [show (2 : ℕ) = 1 + 1 by decide, Finset.sum_range_succ, Finset.sum_range_one]
    simp [term]
  have hSplit := hTerm.sum_add_tsum_nat_add 2
  rw [hTerm01] at hSplit
  have hTermTail : Summable (fun n : ℕ ↦ term (n + 2)) :=
    (summable_nat_add_iff (f := term) 2).mpr hTerm
  have hTermNorm (n : ℕ) : ‖term (n + 2)‖ ≤ (((n + 2 : ℕ) : ℝ) ^ 2)⁻¹ := by
    dsimp [term]
    rw [LSeries.norm_term_eq, ite_eq_right (by omega : n + 2 ≠ 0),
      show (((n + 2 : ℕ) : ℝ) ^ (2 : ℕ)) = (((n + 2 : ℕ) : ℝ) ^ (2 : ℝ)) by
        exact (Real.rpow_natCast _ 2).symm, ← one_div]
    exact div_le_div₀ zero_le_one (χ.norm_le_one _) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n+2)) hs₂)
  have hNormTail : ‖∑' n : ℕ, term (n + 2)‖ ≤ (3 / 4 : ℝ) :=
    (norm_tsum_le_tsum_norm hTermTail.norm).trans
      ((hTermTail.norm.tsum_le_tsum hTermNorm (summable_inv_sq_shift 2)).trans
        inv_sq_tail_le_three_fourths)
  have hSumNorm : (1 : ℝ) ≤ ‖χ.LFunction s‖ + ‖∑' n : ℕ, term (n + 2)‖ := calc
    _ = ‖(1 : ℂ)‖ := norm_one.symm
    _ = ‖χ.LFunction s - ∑' n : ℕ, term (n + 2)‖ := by
      rw [hLFunction, ← hSplit, add_sub_cancel_right]
    _ ≤ _ := norm_sub_le _ _
  change (1 / 4 : ℝ) ≤ ‖χ.LFunction s‖
  linarith only [hNormTail, hSumNorm]

theorem scale_ge_two (q : ℕ) [NeZero q] (t : ℝ) : 2 ≤ (q:ℝ) * (2+|t|) := by
  have h : (1 : ℝ) ≤ q := by exact_mod_cast q.pos_of_neZero
  exact (le_add_of_nonneg_right (abs_nonneg t)).trans (le_mul_of_one_le_left (by positivity) h)

theorem factor_bound (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖poleFactor χ (anchor t)‖ ≤ 4 * ‖regularizedL χ (anchor t)‖ := by
  have hn : anchor t ≠ 1 := by intro e; have := congrArg re e; norm_num [anchor] at this
  rw [regularized_eq χ (.inr hn), norm_mul]
  linarith only [mul_le_mul_of_nonneg_left (right_lower χ (s := anchor t) le_rfl)
    (norm_nonneg (poleFactor χ (anchor t)))]

theorem inner_growth :
    ∃ M : ℝ, 0 < M ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (t : ℝ) (z : ℂ), ‖z‖ < 1/2 →
      ‖regularizedL χ (anchor t + z)‖ ≤ M * ‖regularizedL χ (anchor t)‖ := by
  obtain ⟨B,hB,h⟩ := right_bound
  refine ⟨8 * B, by positivity, ?_⟩
  intro q _ χ t z hz
  have hs : 3/2 ≤ (anchor t + z).re := by
    simp only [add_re, anchor]
    linarith [neg_le_abs z.re, abs_re_le_norm z]
  have hs1 : anchor t + z ≠ 1 := by intro e; norm_num [e] at hs
  have ha := factor_bound χ t
  have hb : 1/4 ≤ ‖regularizedL χ (anchor t)‖ := norm_regularizedL_anchor χ t
  have hsz : ‖poleFactor χ (anchor t + z)‖ ≤ 8 * ‖regularizedL χ (anchor t)‖ := by
    by_cases hχ : χ = 1
    · simp only [poleFactor, hχ, ite_true] at ha hb ⊢
      rw [add_sub_right_comm]
      exact (norm_add_le _ _).trans (by linarith)
    · simp only [poleFactor, hχ, ite_false, norm_one]
      linarith
  rw [regularized_eq χ (.inr hs1), norm_mul]
  exact (mul_le_mul hsz (h q χ _ hs) (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem outer_growth (χ : DirichletCharacter ℂ q) (t : ℝ) (z : ℂ) (hz : ‖z‖ ≤ 7/4) :
    ‖regularizedL χ (anchor t + z)‖ ≤
      900 * ((q:ℝ)*(2 + |t|))^2 * ‖regularizedL χ (anchor t)‖ := by
  have hs : 1/8 ≤ (anchor t + z).re := by
    simp only [add_re, anchor]
    linarith [neg_le_abs z.re, abs_re_le_norm z]
  have hnorm : ‖anchor t‖ ≤ 2 + |t| := by
    rw [show anchor t = 2 + (t:ℂ)*I by apply Complex.ext <;> simp [anchor]]
    exact (norm_add_le _ _).trans_eq (by simp [norm_real, Real.norm_eq_abs])
  have ha : (1:ℝ)/4 ≤ ‖regularizedL χ (anchor t)‖ := norm_regularizedL_anchor χ t
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast q.pos_of_neZero
  calc
    ‖regularizedL χ (anchor t + z)‖ ≤ 25 * (q:ℝ) * (1 + ‖anchor t + z‖)^2 :=
      by by_cases hχ : χ = 1 <;> simpa [regularizedL, hχ] using
           DirichletGrowth.norm_regularizedLFunction_le χ hs
    _ ≤ 25 * (q:ℝ)^2 * (3*(2+|t|))^2 := by
      gcongr
      · exact le_self_pow₀ hq (by decide)
      · linarith [norm_add_le (anchor t) z, abs_nonneg t]
    _ = 900 * ((q:ℝ)*(2+|t|))^2 * (1/4) := by ring
    _ ≤ 900 * ((q:ℝ)*(2+|t|))^2 * ‖regularizedL χ (anchor t)‖ := by gcongr

theorem zero_free_disk (hg : PrimitiveGRH) (χ : DirichletCharacter ℂ q)
    (t : ℝ) (z : ℂ) (hz : ‖z‖ < 3/2) :
    regularizedL χ (anchor t + z) ≠ 0 := by
  apply regularizedL_ne χ (all_of_primitive hg)
  simp only [add_re, anchor]
  linarith [neg_le_abs z.re, abs_re_le_norm z]

/-- Uniformly in t, the real part of the normalized logarithm is bounded on the
inner disk and grows at most logarithmically on the full zero-free disk. -/
theorem disk_log (hg : PrimitiveGRH) :
    ∃ M : ℝ, 0 < M ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ), ∃ J : ℂ → ℂ, J 0 = 0 ∧
      DifferentiableOn ℂ J (ball 0 (3/2)) ∧
      (∀ z : ℂ, ‖z‖ < 1/2 → (J z).re ≤ M) ∧
      (∀ z : ℂ, ‖z‖ < 3/2 → (J z).re ≤ 20*Real.log ((q:ℝ)*(2+|t|))) ∧
      ∀ z : ℂ, ‖z‖ < 3/2 →
        (J z).re = Real.log ‖regularizedL χ (anchor t+z)‖ - Real.log ‖regularizedL χ (anchor t)‖ := by
  obtain ⟨M,hM,h⟩ := inner_growth
  refine ⟨M,hM,fun q _ χ t => ?_⟩
  let g := fun z : ℂ => regularizedL χ (anchor t+z)
  have hd : AnalyticOnNhd ℂ g (ball 0 (3/2)) := by
    intro z _
    exact (analytic_regularizedL χ (anchor t + z) (mem_univ _)).comp (analyticAt_const.add analyticAt_id)
  obtain ⟨J,hJ0,hJd,hJ⟩ := DiskLog.exists_normalizedLog_on_ball
    (by norm_num : (0:ℝ) < 3/2) hd fun z hz => zero_free_disk hg χ t z (mem_ball_zero_iff.mp hz)
  have hj (z : ℂ) (hz : ‖z‖ < 3/2) :
      (J z).re = Real.log ‖regularizedL χ (anchor t+z)‖ - Real.log ‖regularizedL χ (anchor t)‖ := by
    simpa only [g, add_zero] using hJ z (mem_ball_zero_iff.mpr hz)
  have ht : 0 < ‖regularizedL χ (anchor t)‖ := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4)
    (norm_regularizedL_anchor χ t)
  refine ⟨J,hJ0,fun z hz => (hJd z hz).differentiableAt.differentiableWithinAt,?_,?_,hj⟩
  · intro z hz
    rw [hj z (by linarith)]
    exact (log_comparison (norm_pos_iff.mpr (zero_free_disk hg χ t z (by linarith))) ht
      (h q χ t z hz)).trans (by linarith [Real.log_le_sub_one_of_pos hM])
  · intro z hz
    rw [hj z hz]
    refine (log_comparison (norm_pos_iff.mpr (zero_free_disk hg χ t z hz)) ht
      (outer_growth χ t z (by linarith))).trans ?_
    have hscale : 0 < (q:ℝ)*(2+|t|) := lt_of_lt_of_le (by norm_num) (scale_ge_two q t)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have hk := Real.log_le_log (by norm_num : (0:ℝ) < 900) (by norm_num : (900:ℝ) ≤ 2^10)
    rw [Real.log_pow] at hk
    push_cast at *
    linarith [Real.log_le_log (by norm_num : (0:ℝ) < 2) (scale_ge_two q t), Real.log_two_gt_d9]

/-- Uniform two-sided comparison, normalized by the value at the center. -/
theorem disk_comparison (hg : PrimitiveGRH) {r ε : ℝ} (hr : 1 ≤ r) (hr' : r < 3/2)
    (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (t : ℝ) (z : ℂ), ‖z‖ ≤ r →
      ‖regularizedL χ (anchor t+z)‖ ≤ C * ((q:ℝ)*(2+|t|))^ε * ‖regularizedL χ (anchor t)‖ ∧
      ‖regularizedL χ (anchor t)‖ ≤ C * ((q:ℝ)*(2+|t|))^ε * ‖regularizedL χ (anchor t+z)‖ := by
  obtain ⟨M,hM,h⟩ := disk_log hg
  obtain ⟨D,hd⟩ := small_log hr hr' he hM
  refine ⟨Real.exp D,Real.exp_pos _,?_⟩
  intro q _ χ t z hz
  obtain ⟨J,h0,hj,hi,ho,he'⟩ := h q χ t
  have hQ := scale_ge_two q t
  have hQ' : 0 < (q:ℝ)*(2+|t|) := by linarith
  have ht := Real.log_pos (by linarith : 1 < (q:ℝ)*(2+|t|))
  have hb := hd J _ ht h0 hj hi ho z hz
  have hu := he' z (hz.trans_lt hr')
  have ha : 0 < ‖regularizedL χ (anchor t)‖ :=
    lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) (norm_regularizedL_anchor χ t)
  have hf := norm_pos_iff.mpr (zero_free_disk hg χ t z (hz.trans_lt hr'))
  have step {a b : ℝ} (h₁ : 0 < a) (h₂ : 0 < b)
      (hab : Real.log a - Real.log b ≤ D + Real.log ((q:ℝ)*(2+|t|))*ε) :
      a ≤ Real.exp D * ((q:ℝ)*(2+|t|))^ε * b := by
    have h' := Real.exp_le_exp.mpr hab
    rw [Real.exp_sub, Real.exp_log h₁, Real.exp_log h₂, Real.exp_add,
      ← Real.rpow_def_of_pos hQ'] at h'
    exact (div_le_iff₀ h₂).mp h'
  exact ⟨step hf ha (by linarith [re_le_norm (J z)]),
    step ha hf (by linarith [neg_le_abs (J z).re, abs_re_le_norm (J z)])⟩

theorem anchor_dist {s : ℂ} (hs : s.re ≤ 2) :
    ‖s - anchor s.im‖ = 2 - s.re := by
  rw [show s - anchor s.im = ((s.re - 2 : ℝ) : ℂ) by apply Complex.ext <;> simp [anchor],
    norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
  ring

end Growth

open Growth Zeta

/-- On the whole half-plane separated from the critical line, including
the removable point for every principal character. -/
theorem charInv_growth (hg : PrimitiveGRH) (δ ε : ℝ) (hd : 0 < δ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      1/2 + δ ≤ s.re → ‖charInv χ s‖ ≤ C * ((q:ℝ) * (2 + |s.im|))^ε := by
  let r := max 1 (3/2 - δ)
  have hr : r < 3/2 := max_lt (by norm_num) (by linarith)
  obtain ⟨C,hC,h⟩ := disk_comparison hg (le_max_left _ _) hr he
  refine ⟨4 * (C + 1), by positivity, ?_⟩
  intro q _ χ s hs
  have hq := scale_ge_two q s.im
  have hp : 1 ≤ ((q:ℝ)*(2+|s.im|))^ε := Real.one_le_rpow (by linarith) he.le
  rcases le_total s.re 2 with h'|h'
  · have hz : ‖s - anchor s.im‖ ≤ r := by
      rw [anchor_dist h']
      exact le_trans (by linarith : 2-s.re ≤ 3/2-δ) (le_max_right _ _)
    have hu := (h q χ s.im _ hz).2
    rw [add_sub_cancel] at hu
    have hn : ‖poleFactor χ s‖ ≤ ‖poleFactor χ (anchor s.im)‖ := by
      by_cases hχ : χ = 1
      · simp only [poleFactor, hχ, ite_true]
        apply le_of_sq_le_sq _ (norm_nonneg _)
        simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, one_re, one_im, anchor]
        nlinarith
      · simp [poleFactor,hχ]
    rw [charInv, norm_div, div_le_iff₀ (norm_pos_iff.mpr
      (regularizedL_ne χ (all_of_primitive hg) (by linarith : 1/2 < s.re)))]
    refine (hn.trans (factor_bound χ _)).trans ?_
    calc
      _ ≤ 4 * (C * ((q:ℝ)*(2+|s.im|))^ε * ‖regularizedL χ s‖) := by gcongr
      _ = 4 * C * ((q:ℝ)*(2+|s.im|))^ε * ‖regularizedL χ s‖ := by ring
      _ ≤ _ := by gcongr; linarith
  · have hs1 : s ≠ 1 := by intro e; norm_num [e] at h'
    rw [charInv_eq χ (.inr hs1), norm_inv]
    have hb := inv_anti₀ (by norm_num : (0:ℝ) < 1/4) (right_lower χ h')
    exact hb.trans ((by norm_num; linarith : (1/4:ℝ)⁻¹ ≤ 4 * (C+1)).trans
      (le_mul_of_one_le_right (by positivity) hp))

theorem inv_LFunction_growth (hg : PrimitiveGRH) (δ ε : ℝ) (hd : 0 < δ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      1/2 + δ ≤ s.re → (χ ≠ 1 ∨ s ≠ 1) →
      ‖(χ.LFunction s)⁻¹‖ ≤ C * ((q:ℝ) * (2 + |s.im|))^ε := by
  obtain ⟨C,hC,h⟩ := charInv_growth hg δ ε hd he
  exact ⟨C,hC,fun q _ χ s hs hn => by rw [← charInv_eq χ hn]; exact h q χ s hs⟩

end
end GRHPillars
