/-
Adapted from Jing Qian's single-stage posterior resampling proof.
Copyright (c) 2026 Jing Qian. Released under the MIT license in LICENSE.
See the accompanying report for changes to the parameters and certificates.
-/
import FranklUnionClosedEntropy.FucSite
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace FranklUnionClosedEntropy

lemma binEnt_convex_combo_one {z t : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * binEnt z ≤ binEnt ((1 - t) * z + t) := by
  have h1 : (1 - t) * Real.negMulLog z + t * Real.negMulLog 1 ≤
      Real.negMulLog ((1 - t) * z + t * 1) :=
    Real.concaveOn_negMulLog.2 (Set.mem_Ici.mpr hz0) (Set.mem_Ici.mpr zero_le_one)
      (by linarith) ht0 (by ring)
  have h2 : (1 - t) * Real.negMulLog (1 - z) + t * Real.negMulLog 0 ≤
      Real.negMulLog ((1 - t) * (1 - z) + t * 0) :=
    Real.concaveOn_negMulLog.2 (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr le_rfl)
      (by linarith) ht0 (by ring)
  simp only [Real.negMulLog_one, Real.negMulLog_zero, mul_zero, add_zero, mul_one] at h1 h2
  have hrew : (1 - t) * (1 - z) = 1 - ((1 - t) * z + t) := by ring
  rw [hrew] at h2
  unfold binEnt
  linarith

lemma binEnt_concaveOn : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) binEnt := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have h1 := Real.concaveOn_negMulLog.2 (Set.mem_Ici.mpr hx.1) (Set.mem_Ici.mpr hy.1) ha hb hab
  have h2 := Real.concaveOn_negMulLog.2 (x := 1 - x) (y := 1 - y)
    (Set.mem_Ici.mpr (by linarith [hx.2])) (Set.mem_Ici.mpr (by linarith [hy.2])) ha hb hab
  have hrew : a * (1 - x) + b * (1 - y) = 1 - (a * x + b * y) := by
    calc a * (1 - x) + b * (1 - y) = (a + b) - (a * x + b * y) := by ring
      _ = 1 - (a * x + b * y) := by rw [hab]
  simp only [smul_eq_mul] at h1 h2 ⊢
  rw [hrew] at h2
  unfold binEnt
  linarith

lemma hasDerivAt_binEnt {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt binEnt (Real.log (1 - x) - Real.log x) x := by
  have h1mx : 0 < 1 - x := by linarith
  have h1 : HasDerivAt Real.negMulLog (-(Real.log x + 1)) x := by
    have hl := ((hasDerivAt_id' x).fun_mul (Real.hasDerivAt_log hx0.ne')).fun_neg
    have hval : -(1 * Real.log x + x * x⁻¹) = -(Real.log x + 1) := by
      field_simp [hx0.ne']
    rw [hval] at hl
    have hfun : (fun t : ℝ => -(t * Real.log t)) = Real.negMulLog := by
      funext t; simp [Real.negMulLog]
    rwa [hfun] at hl
  have h2 : HasDerivAt (fun t => Real.negMulLog (1 - t)) (Real.log (1 - x) + 1) x := by
    have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
    have hl := (hsub.fun_mul (hsub.log h1mx.ne')).fun_neg
    have hval : -((-1) * Real.log (1 - x) + (1 - x) * (-1 / (1 - x))) = Real.log (1 - x) + 1 := by
      field_simp [h1mx.ne']; ring
    rw [hval] at hl
    have hfun : (fun t : ℝ => -((1 - t) * Real.log (1 - t))) = fun t => Real.negMulLog (1 - t) := by
      funext t; simp [Real.negMulLog]; ring
    rwa [hfun] at hl
  have hsum := h1.fun_add h2
  have hval : -(Real.log x + 1) + (Real.log (1 - x) + 1) = Real.log (1 - x) - Real.log x := by ring
  rw [hval] at hsum
  exact hsum

lemma binEnt_strictAntiOn_half : StrictAntiOn binEnt (Set.Icc (1 / 2 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (1 / 2 : ℝ) 1)
  · exact (Real.continuous_negMulLog.add
      (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))).continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_binEnt (by linarith [hx.1]) hx.2).deriv]
    have hlt : 1 - x < x := by linarith [hx.1]
    have h1mx : 0 < 1 - x := by linarith [hx.2]
    linarith [Real.log_lt_log h1mx hlt]

lemma binEnt_antitoneOn_half : AntitoneOn binEnt (Set.Icc (1 / 2 : ℝ) 1) :=
  binEnt_strictAntiOn_half.antitoneOn

lemma W_table_ge_three_quarters_binEnt (J : FinDist (Fin 4 × Fin 4))
    (hcompat : ∀ p : Fin 4 × Fin 4, isCompat p.1 p.2 = false → J.p p = 0) :
    (3 / 4 : ℝ) * binEnt (J.p (0, 0)) ≤ W_table J := by
  set z := J.p (0, 0)
  have hz0 : 0 ≤ z := J.nonneg (0, 0)
  have hz1 : z ≤ 1 := J.le_one (0, 0)
  have hmap_false : ∀ k : Fin 4,
      (J.map (fun p => crossBit k p.1 p.2)).p false =
        z + J.p (match k with
          | ⟨0, _⟩ => (1, 1) | ⟨1, _⟩ => (1, 2) | ⟨2, _⟩ => (2, 1) | ⟨3, _⟩ => (2, 2)) := by
    intro k
    simp only [FinDist.map, Fintype.sum_prod_type]
    fin_cases k <;>
    · simp only [Fin.sum_univ_four, Fin.mk_zero, Fin.mk_one]
      have h01 := hcompat (0, 1) rfl
      have h02 := hcompat (0, 2) rfl
      have h10 := hcompat (1, 0) rfl
      have h20 := hcompat (2, 0) rfl
      simp [crossBit, statePair, z, h01, h02, h10, h20]
  have hsum5 : z + J.p (1, 1) + J.p (1, 2) + J.p (2, 1) + J.p (2, 2) ≤ 1 := by
    have htot := J.sum_eq_one
    rw [Fintype.sum_prod_type] at htot
    simp only [Fin.sum_univ_four] at htot
    have hnn := fun a b : Fin 4 => J.nonneg (a, b)
    linarith [hnn 0 1, hnn 0 2, hnn 0 3, hnn 1 0, hnn 1 3, hnn 2 0, hnn 2 3,
              hnn 3 0, hnn 3 1, hnn 3 2, hnn 3 3]
  unfold W_table
  simp only [Fin.sum_univ_four, FinDist.H, FinDist.ent_bool]
  rw [hmap_false 0, hmap_false 1, hmap_false 2, hmap_false 3]
  dsimp only
  by_cases hz_eq : z = 1
  · have hnn := fun a b : Fin 4 => J.nonneg (a, b)
    have h11 : J.p (1, 1) = 0 := by linarith [hnn 1 1, hnn 1 2, hnn 2 1, hnn 2 2]
    have h12 : J.p (1, 2) = 0 := by linarith [hnn 1 1, hnn 1 2, hnn 2 1, hnn 2 2]
    have h21 : J.p (2, 1) = 0 := by linarith [hnn 1 1, hnn 1 2, hnn 2 1, hnn 2 2]
    have h22 : J.p (2, 2) = 0 := by linarith [hnn 1 1, hnn 1 2, hnn 2 1, hnn 2 2]
    simp [hz_eq, h11, h12, h21, h22, binEnt_one]
  · have h1mz : 0 < 1 - z := lt_of_le_of_ne (by linarith) (by intro h; exact hz_eq (by linarith))
    have hstep : ∀ d : ℝ, 0 ≤ d → d ≤ 1 - z → (1 - d / (1 - z)) * binEnt z ≤ binEnt (z + d) := by
      intro d hd0 hd1
      have ht0 : 0 ≤ d / (1 - z) := div_nonneg hd0 h1mz.le
      have ht1 : d / (1 - z) ≤ 1 := (div_le_one h1mz).mpr hd1
      have hconv := binEnt_convex_combo_one hz0 hz1 ht0 ht1
      have hrew : (1 - d / (1 - z)) * z + d / (1 - z) = z + d := by
        field_simp [h1mz.ne']; ring
      rwa [hrew] at hconv
    have hnn := fun a b : Fin 4 => J.nonneg (a, b)
    have h1 := hstep (J.p (1, 1)) (hnn 1 1) (by linarith [hnn 1 2, hnn 2 1, hnn 2 2])
    have h2 := hstep (J.p (1, 2)) (hnn 1 2) (by linarith [hnn 1 1, hnn 2 1, hnn 2 2])
    have h3 := hstep (J.p (2, 1)) (hnn 2 1) (by linarith [hnn 1 1, hnn 1 2, hnn 2 2])
    have h4 := hstep (J.p (2, 2)) (hnn 2 2) (by linarith [hnn 1 1, hnn 1 2, hnn 2 1])
    have hlam : (J.p (1, 1) + J.p (1, 2) + J.p (2, 1) + J.p (2, 2)) / (1 - z) ≤ 1 :=
      (div_le_one h1mz).mpr (by linarith)
    have hsum_lam : (1 - J.p (1, 1) / (1 - z)) + (1 - J.p (1, 2) / (1 - z)) +
        (1 - J.p (2, 1) / (1 - z)) + (1 - J.p (2, 2) / (1 - z)) ≥ 3 := by
      have : J.p (1, 1) / (1 - z) + J.p (1, 2) / (1 - z) +
          J.p (2, 1) / (1 - z) + J.p (2, 2) / (1 - z) =
          (J.p (1, 1) + J.p (1, 2) + J.p (2, 1) + J.p (2, 2)) / (1 - z) := by ring
      linarith
    have hbe_nn : 0 ≤ binEnt z := binEnt_nonneg hz0 hz1
    have h3be : 3 * binEnt z ≤
        ((1 - J.p (1, 1) / (1 - z)) + (1 - J.p (1, 2) / (1 - z)) +
         (1 - J.p (2, 1) / (1 - z)) + (1 - J.p (2, 2) / (1 - z))) * binEnt z :=
      mul_le_mul_of_nonneg_right hsum_lam hbe_nn
    linarith

lemma S_site_ge_low_linear {n : ℕ} (μ : FinDist (Word n)) (i : Fin n) :
    (11 / 4 : ℝ) * u_site μ i - 3 * e_site μ i ≤ S_site μ i := by
  have hw : (3 / 4 : ℝ) * v_site μ i ≤ w_site μ i := by
    rw [w_site_eq_sum_W_table, v_site_eq_sum_binEnt_zero, Finset.mul_sum]
    refine Finset.sum_le_sum fun f _ => ?_
    split_ifs with hf
    · rw [← mul_assoc, mul_comm (3 / 4 : ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (W_table_ge_three_quarters_binEnt _ fun p hnc => condDist_quadWord_compat μ i f hf hnc) hf.le
    · simp
  have hj := j_site_le_low μ i
  have hv := v_site_le_u_site μ i
  unfold S_site
  linarith

noncomputable def entRatio (x : ℝ) : ℝ := binEnt x / x

lemma entRatio_one : entRatio 1 = 0 := by simp [entRatio, binEnt_one]

lemma entRatio_continuousOn : ContinuousOn entRatio (Set.Ioc (0 : ℝ) 1) := by
  refine ContinuousOn.div ?_ continuousOn_id (fun x hx => hx.1.ne')
  exact (Real.continuous_negMulLog.add
    (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))).continuousOn

lemma hasDerivAt_entRatio {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt entRatio (Real.log (1 - x) / x ^ 2) x := by
  have hdiv := (hasDerivAt_binEnt hx0 hx1).div (hasDerivAt_id' x) hx0.ne'
  have hval : ((Real.log (1 - x) - Real.log x) * x - binEnt x * 1) / x ^ 2 =
      Real.log (1 - x) / x ^ 2 := by
    rw [binEnt_eq]; field_simp [hx0.ne']; ring
  rwa [hval] at hdiv

lemma entRatio_strictAntiOn : StrictAntiOn entRatio (Set.Ioc (0 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc 0 1) entRatio_continuousOn
  intro x hx
  rw [interior_Ioc] at hx
  rw [(hasDerivAt_entRatio hx.1 hx.2).deriv]
  have hlog : Real.log (1 - x) < 0 := Real.log_neg (by linarith [hx.2]) (by linarith [hx.1])
  exact div_neg_of_neg_of_pos hlog (sq_pos_of_pos hx.1)

lemma exists_entRatio_eq {r : ℝ} (hr : 0 < r) : ∃ q ∈ Set.Ioo (0 : ℝ) 1, entRatio q = r := by
  set a : ℝ := Real.exp (-(r + 1)) / 2
  have ha0 : 0 < a := by positivity
  have ha1 : a < 1 := by
    have hexp : Real.exp (-(r + 1)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    simp only [a]; linarith
  have hAa : r < entRatio a := by
    have h1ma : 0 ≤ Real.negMulLog (1 - a) := Real.negMulLog_nonneg (by linarith) (by linarith)
    have hge : -Real.log a ≤ entRatio a := by
      unfold entRatio binEnt
      rw [Real.negMulLog, add_div]
      have h1 : -a * Real.log a / a = -Real.log a := by field_simp [ha0.ne']
      have h2 : 0 ≤ Real.negMulLog (1 - a) / a := div_nonneg h1ma ha0.le
      linarith
    have hloga : Real.log a = -(r + 1) - Real.log 2 := by
      simp only [a, Real.log_div (Real.exp_pos _).ne' (by norm_num : (2 : ℝ) ≠ 0), Real.log_exp]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  have hcont : ContinuousOn entRatio (Set.Icc a 1) :=
    entRatio_continuousOn.mono fun x hx => ⟨lt_of_lt_of_le ha0 hx.1, hx.2⟩
  have hmem : r ∈ Set.Icc (entRatio 1) (entRatio a) := by
    rw [entRatio_one]; exact ⟨hr.le, hAa.le⟩
  rcases intermediate_value_Icc' ha1.le hcont hmem with ⟨q, hq_mem, hq_eq⟩
  refine ⟨q, ⟨lt_of_lt_of_le ha0 hq_mem.1, ?_⟩, hq_eq⟩
  by_contra hge
  have hq1 : q = 1 := le_antisymm hq_mem.2 (le_of_not_gt hge)
  rw [hq1, entRatio_one] at hq_eq
  linarith

end FranklUnionClosedEntropy
