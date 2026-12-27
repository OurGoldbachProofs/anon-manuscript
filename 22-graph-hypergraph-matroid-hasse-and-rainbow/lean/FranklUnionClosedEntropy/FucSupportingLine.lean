/-
Adapted from Jing Qian's single-stage posterior resampling proof.
Copyright (c) 2026 Jing Qian. Released under the MIT license in LICENSE.
See the accompanying report for changes to the parameters and certificates.
-/
import FranklUnionClosedEntropy.FucConcavity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace FranklUnionClosedEntropy

lemma phi_superlinear {y x : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1)
    (_hx0 : 0 < x) (hx1 : x < 1) :
    (1 - y * x) * Real.log (1 - y * x) ≤ y * ((1 - x) * Real.log (1 - x)) := by
  have h := Real.concaveOn_negMulLog.2 (Set.mem_Ici.mpr zero_le_one)
    (Set.mem_Ici.mpr (by linarith : 0 ≤ 1 - x)) (by linarith : 0 ≤ 1 - y) hy0.le (by ring)
  simp only [smul_eq_mul, Real.negMulLog_one, mul_zero, zero_add] at h
  have hrew : (1 - y) * 1 + y * (1 - x) = 1 - y * x := by ring
  rw [hrew, Real.negMulLog, Real.negMulLog] at h
  linarith

lemma ratio_antitoneOn {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    AntitoneOn (fun x => Real.log (1 - y * x) / (y * Real.log (1 - x))) (Set.Ioo (0 : ℝ) 1) := by
  have hd : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun t => Real.log (1 - y * t) / (y * Real.log (1 - t)))
        (((1 - y * x) * Real.log (1 - y * x) - y * ((1 - x) * Real.log (1 - x))) /
          (y * (1 - y * x) * (1 - x) * (Real.log (1 - x)) ^ 2)) x := by
    intro x hx
    have h1mx : 0 < 1 - x := by linarith [hx.2]
    have h1myx : 0 < 1 - y * x := by nlinarith [hx.1, hx.2]
    have hlogx : Real.log (1 - x) < 0 := Real.log_neg h1mx (by linarith [hx.1])
    have hden_ne : y * Real.log (1 - x) ≠ 0 := mul_ne_zero hy0.ne' hlogx.ne
    have hu : HasDerivAt (fun t => Real.log (1 - y * t)) (-y / (1 - y * x)) x := by
      have hin : HasDerivAt (fun t : ℝ => 1 - y * t) (-y) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id' x).const_mul y)
      simpa using hin.log h1myx.ne'
    have hv : HasDerivAt (fun t => y * Real.log (1 - t)) (-y / (1 - x)) x := by
      have hin : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
      have hl := (hin.log h1mx.ne').const_mul y
      have hval : y * (-1 / (1 - x)) = -y / (1 - x) := by ring
      rwa [hval] at hl
    have hdiv := hu.div hv hden_ne
    have hval : ((-y / (1 - y * x)) * (y * Real.log (1 - x)) -
        Real.log (1 - y * x) * (-y / (1 - x))) / (y * Real.log (1 - x)) ^ 2 =
        ((1 - y * x) * Real.log (1 - y * x) - y * ((1 - x) * Real.log (1 - x))) /
          (y * (1 - y * x) * (1 - x) * (Real.log (1 - x)) ^ 2) := by
      field_simp [hy0.ne', h1mx.ne', h1myx.ne', hlogx.ne]; ring
    rwa [hval] at hdiv
  apply antitoneOn_of_deriv_nonpos (convex_Ioo 0 1)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · intro x hx
    exact (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := interior_subset hx
    rw [(hd x hx').deriv]
    have hnum : (1 - y * x) * Real.log (1 - y * x) - y * ((1 - x) * Real.log (1 - x)) ≤ 0 := by
      linarith [phi_superlinear hy0 hy1 hx'.1 hx'.2]
    have h1mx : 0 < 1 - x := by linarith [hx'.2]
    have h1myx : 0 < 1 - y * x := by nlinarith [hx'.1, hx'.2]
    have hlogx : Real.log (1 - x) < 0 := Real.log_neg h1mx (by linarith [hx'.1])
    have hlog_sq : 0 < (Real.log (1 - x)) ^ 2 := sq_pos_of_ne_zero hlogx.ne
    have hden : 0 < y * (1 - y * x) * (1 - x) * (Real.log (1 - x)) ^ 2 := by positivity
    exact div_nonpos_of_nonpos_of_nonneg hnum hden.le

lemma entRatio_supporting_line {y q x : ℝ}
    (hy0 : 0 < y) (hy1 : y ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    let c := Real.log (1 - y * q) / (y * Real.log (1 - q))
    entRatio (y * q) + c * (entRatio x - entRatio q) ≤ entRatio (y * x) := by
  intro c
  let g : ℝ → ℝ := fun t => entRatio (y * t) - entRatio (y * q) - c * (entRatio t - entRatio q)
  have hg_cont : ContinuousOn g (Set.Ioc (0 : ℝ) 1) := by
    have h1 : ContinuousOn (fun t => entRatio (y * t)) (Set.Ioc (0 : ℝ) 1) :=
      entRatio_continuousOn.comp (continuousOn_const.mul continuousOn_id)
        fun t ht => ⟨mul_pos hy0 ht.1, by nlinarith [ht.1, ht.2]⟩
    exact (h1.sub continuousOn_const).sub
      (continuousOn_const.mul (entRatio_continuousOn.sub continuousOn_const))
  have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g ((Real.log (1 - t) / t ^ 2) *
        (Real.log (1 - y * t) / (y * Real.log (1 - t)) - c)) t := by
    intro t ht
    have hyt0 : 0 < y * t := mul_pos hy0 ht.1
    have hyt1 : y * t < 1 := by nlinarith [ht.1, ht.2]
    have hd1 : HasDerivAt (fun u => entRatio (y * u))
        ((Real.log (1 - y * t) / (y * t) ^ 2) * y) t := by
      have hlin : HasDerivAt (fun u : ℝ => y * u) y t := by
        simpa using (hasDerivAt_id' t).const_mul y
      exact (hasDerivAt_entRatio hyt0 hyt1).comp t hlin
    have hd2 : HasDerivAt (fun u => entRatio u - entRatio q) (Real.log (1 - t) / t ^ 2) t := by
      simpa using (hasDerivAt_entRatio ht.1 ht.2).sub_const (entRatio q)
    have hdiff := (hd1.sub_const (entRatio (y * q))).fun_sub (hd2.const_mul c)
    have hlogt : Real.log (1 - t) < 0 := Real.log_neg (by linarith [ht.2]) (by linarith [ht.1])
    have hval : (Real.log (1 - y * t) / (y * t) ^ 2) * y - c * (Real.log (1 - t) / t ^ 2) =
        (Real.log (1 - t) / t ^ 2) * (Real.log (1 - y * t) / (y * Real.log (1 - t)) - c) := by
      field_simp [hy0.ne', ht.1.ne', hlogt.ne]
    rwa [hval] at hdiff
  have hgq : g q = 0 := by simp [g]
  have hanti := ratio_antitoneOn hy0 hy1
  by_cases hxq : x ≤ q
  · have hdec : AntitoneOn g (Set.Ioc 0 q) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 q)
      · exact hg_cont.mono fun t ht => ⟨ht.1, ht.2.trans hq1.le⟩
      · intro t ht
        rw [interior_Ioc] at ht
        exact (hg_deriv t ⟨ht.1, ht.2.trans hq1⟩).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ioc] at ht
        have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hq1⟩
        rw [(hg_deriv t ht').deriv]
        have hlogt : Real.log (1 - t) < 0 := Real.log_neg (by linarith [ht'.2]) (by linarith [ht'.1])
        have hfac1 : Real.log (1 - t) / t ^ 2 ≤ 0 :=
          (div_neg_of_neg_of_pos hlogt (sq_pos_of_pos ht'.1)).le
        have hfac2 : 0 ≤ Real.log (1 - y * t) / (y * Real.log (1 - t)) - c := by
          have := hanti ht' ⟨hq0, hq1⟩ ht.2.le
          linarith
        exact mul_nonpos_of_nonpos_of_nonneg hfac1 hfac2
    have hle := hdec ⟨hx0, hxq⟩ ⟨hq0, le_rfl⟩ hxq
    rw [hgq] at hle
    dsimp only [g] at hle
    linarith
  · have hqx : q ≤ x := le_of_not_ge hxq
    have hinc : MonotoneOn g (Set.Icc q 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc q 1)
      · exact hg_cont.mono fun t ht => ⟨lt_of_lt_of_le hq0 ht.1, ht.2⟩
      · intro t ht
        rw [interior_Icc] at ht
        exact (hg_deriv t ⟨hq0.trans ht.1, ht.2⟩).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨hq0.trans ht.1, ht.2⟩
        rw [(hg_deriv t ht').deriv]
        have hlogt : Real.log (1 - t) < 0 := Real.log_neg (by linarith [ht'.2]) (by linarith [ht'.1])
        have hfac1 : Real.log (1 - t) / t ^ 2 ≤ 0 :=
          (div_neg_of_neg_of_pos hlogt (sq_pos_of_pos ht'.1)).le
        have hfac2 : Real.log (1 - y * t) / (y * Real.log (1 - t)) - c ≤ 0 := by
          have := hanti ⟨hq0, hq1⟩ ht' ht.1.le
          linarith
        exact mul_nonneg_of_nonpos_of_nonpos hfac1 hfac2
    have hle := hinc ⟨le_rfl, hq1.le⟩ ⟨hqx, hx1⟩ hqx
    rw [hgq] at hle
    dsimp only [g] at hle
    linarith

lemma u_site_ge_sq_entRatio {n : ℕ} (μ : FinDist (Word n)) (i : Fin n)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hm_pos : 0 < (μ.map (fun x => x i)).p false)
    (hAq : entRatio q = e_site μ i / (μ.map (fun x => x i)).p false) :
    ((μ.map (fun x => x i)).p false) ^ 2 * entRatio (q ^ 2) ≤ u_site μ i := by
  set m := (μ.map (fun x => x i)).p false
  set π := pastDist μ i
  set Q := omitForecast μ i
  have hm_eq : ∑ p : Word n, π.p p * Q p = m := mean_omitForecast μ i
  have he_eq : ∑ p : Word n, π.p p * binEnt (Q p) = e_site μ i := (e_site_eq_sum_binEnt μ i).symm
  have hstep1 : ∀ y : ℝ, 0 < y → y ≤ 1 →
      m * (y * entRatio (y * q)) ≤ ∑ p : Word n, π.p p * binEnt (y * Q p) := by
    intro y hy0 hy1
    set c := Real.log (1 - y * q) / (y * Real.log (1 - q))
    have hterm : ∀ p : Word n,
        y * (π.p p * Q p * entRatio (y * q) + c * (π.p p * binEnt (Q p) - π.p p * Q p * entRatio q)) ≤
        π.p p * binEnt (y * Q p) := by
      intro p
      by_cases hQ0 : Q p = 0
      · simp [hQ0, binEnt_zero]
      · have hQp_pos : 0 < Q p := lt_of_le_of_ne (omitForecast_nonneg μ i p) (Ne.symm hQ0)
        have hQp_le : Q p ≤ 1 := omitForecast_le_one μ i p
        have hsupp := entRatio_supporting_line hy0 hy1 hq0 hq1 hQp_pos hQp_le
        have hmul := mul_le_mul_of_nonneg_left hsupp (mul_nonneg (π.nonneg p) (mul_nonneg hy0.le hQp_pos.le))
        have hL : π.p p * (y * Q p) * entRatio (y * Q p) = π.p p * binEnt (y * Q p) := by
          unfold entRatio; field_simp [(mul_pos hy0 hQp_pos).ne']
        have hR : π.p p * (y * Q p) * (entRatio (y * q) + c * (entRatio (Q p) - entRatio q)) =
            y * (π.p p * Q p * entRatio (y * q) + c * (π.p p * binEnt (Q p) - π.p p * Q p * entRatio q)) := by
          unfold entRatio; field_simp [hQp_pos.ne']
        linarith
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun p _ => hterm p
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, hm_eq,
        ← Finset.mul_sum, Finset.sum_sub_distrib, he_eq, ← Finset.sum_mul, hm_eq] at hsum
    have hcancel : e_site μ i - m * entRatio q = 0 := by
      rw [hAq]; field_simp [hm_pos.ne']; ring
    rw [hcancel, mul_zero, add_zero] at hsum
    linarith
  rw [u_site_eq_sum_binEnt]
  have h1 : ∑ p₁ : Word n, π.p p₁ * (m * (Q p₁ * entRatio (Q p₁ * q))) ≤
      ∑ p₁ : Word n, ∑ p₂ : Word n, π.p p₁ * π.p p₂ * binEnt (Q p₁ * Q p₂) := by
    refine Finset.sum_le_sum fun p₁ _ => ?_
    have hrew : ∑ p₂ : Word n, π.p p₁ * π.p p₂ * binEnt (Q p₁ * Q p₂) =
        π.p p₁ * ∑ p₂ : Word n, π.p p₂ * binEnt (Q p₁ * Q p₂) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₂ _ => by ring
    rw [hrew]
    by_cases hQ1 : Q p₁ = 0
    · simp [hQ1, binEnt_zero]
    · have hQ1_pos : 0 < Q p₁ := lt_of_le_of_ne (omitForecast_nonneg μ i p₁) (Ne.symm hQ1)
      exact mul_le_mul_of_nonneg_left (hstep1 (Q p₁) hQ1_pos (omitForecast_le_one μ i p₁)) (π.nonneg p₁)
  have h2_exact : m ^ 2 * entRatio (q ^ 2) ≤
      ∑ p₁ : Word n, π.p p₁ * (m * (Q p₁ * entRatio (Q p₁ * q))) := by
    have hs := hstep1 q hq0 hq1.le
    have hmul := mul_le_mul_of_nonneg_left hs (div_nonneg hm_pos.le hq0.le)
    have hL : (m / q) * (m * (q * entRatio (q * q))) = m ^ 2 * entRatio (q ^ 2) := by
      rw [sq, sq]; field_simp [hq0.ne']
    have hR : (m / q) * ∑ p₁ : Word n, π.p p₁ * binEnt (q * Q p₁) =
        ∑ p₁ : Word n, π.p p₁ * (m * (Q p₁ * entRatio (Q p₁ * q))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      by_cases hQ1 : Q p₁ = 0
      · simp [hQ1, binEnt_zero]
      · have hQ1_pos : 0 < Q p₁ := lt_of_le_of_ne (omitForecast_nonneg μ i p₁) (Ne.symm hQ1)
        unfold entRatio
        rw [mul_comm (Q p₁) q]
        field_simp [hq0.ne', hQ1_pos.ne']
    linarith
  exact h2_exact.trans h1

lemma binEnt_ge_small {d : ℝ} (_hd0 : 0 < d) (hd1 : d < 1) :
    d * (1 - Real.log d - d) ≤ binEnt d := by
  have h1md : 0 < 1 - d := by linarith
  have hlog : Real.log (1 - d) ≤ -d := by
    have := Real.log_le_sub_one_of_pos h1md
    linarith
  rw [binEnt_eq]
  have hmul : (1 - d) * Real.log (1 - d) ≤ (1 - d) * (-d) :=
    mul_le_mul_of_nonneg_left hlog h1md.le
  linarith

lemma binEnt_le_small {d : ℝ} (_hd0 : 0 < d) (hd1 : d < 1) :
    binEnt d ≤ d * (1 - Real.log d) := by
  have h1md : 0 < 1 - d := by linarith
  have hlog : -Real.log (1 - d) ≤ d / (1 - d) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos one_pos h1md)
    rw [one_div, Real.log_inv] at h1
    have h2 : (1 - d)⁻¹ - 1 = d / (1 - d) := by field_simp [h1md.ne']; ring
    linarith
  rw [binEnt_eq]
  have hmul : -(1 - d) * Real.log (1 - d) ≤ (1 - d) * (d / (1 - d)) := by
    have := mul_le_mul_of_nonneg_left hlog h1md.le
    linarith
  have hcancel : (1 - d) * (d / (1 - d)) = d := mul_div_cancel₀ d h1md.ne'
  linarith

end FranklUnionClosedEntropy
