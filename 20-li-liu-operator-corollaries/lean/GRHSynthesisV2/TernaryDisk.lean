module

public import GRHSynthesis.TernarySpectrum

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHSynthesisV2.Ternary
noncomputable section
/- The normalization and divisor construction adapt GRHCanon.TernaryDisk
   and GRHApex.TernaryDisk (Apache-2.0). We keep the reflected pole paired
   with its zero and charge the remaining logarithm only its unused mass. -/
open scoped Topology ComplexConjugate
open Complex Filter Metric Set GRHPillars.DiskLog
open GRHCanon.Ternary (reflected_norm)
set_option maxHeartbeats 1800000

theorem norm_logDeriv_of_zeroFree_ball {g : ℂ → ℂ} {M : ℝ} (hM : 0 < M)
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) (9 / 10)))
    (hg0 : ∀ z ∈ ball (0 : ℂ) (9 / 10), g z ≠ 0)
    (hgBound : ∀ z ∈ ball (0 : ℂ) (9 / 10),
      Real.log ‖g z‖ - Real.log ‖g 0‖ ≤ M) {z : ℂ} (hz : ‖z‖ ≤ 47 / 100) :
    ‖logDeriv g z‖ ≤ 30 * M := by
  have hR : (0 : ℝ) < 9 / 10 := by norm_num
  obtain ⟨J, hJ0, hJDeriv, hJRe⟩ := exists_normalizedLog_on_ball hR hg hg0
  have hJDiff : DifferentiableOn ℂ J (ball (0 : ℂ) (9 / 10)) :=
    fun w hw => (hJDeriv w hw).differentiableAt.differentiableWithinAt
  have hRadius : (0 : ℝ) < 1 / 5 := by norm_num
  have hLocalNorm (w : ℂ) (hw : w ∈ closedBall z (1 / 5)) : ‖w‖ ≤ 67 / 100 := by
    rw [mem_closedBall, Complex.dist_eq] at hw
    linarith [norm_le_norm_sub_add w z]
  have hLocal : closedBall z (1 / 5) ⊆ ball (0 : ℂ) (9 / 10) := by
    intro w hw
    exact mem_ball_zero_iff.mpr ((hLocalNorm w hw).trans_lt (by norm_num))
  have hLocalDiff : DiffContOnCl ℂ J (ball z (1 / 5)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hRadius.ne']
    exact hJDiff.mono hLocal
  have hJImage : MapsTo J (ball (0 : ℂ) (9 / 10)) {w | w.re ≤ M} := by
    intro w hw
    change (J w).re ≤ M
    rw [hJRe w hw]
    exact hgBound w hw
  have hLocalBound (w : ℂ) (hw : w ∈ sphere z (1 / 5)) : ‖J w‖ ≤ 6 * M := by
    have hws := sphere_subset_closedBall hw
    have hwBig := hLocal hws
    have hSmall := hLocalNorm w hws
    have hDpos : 0 < (9 / 10 : ℝ) - ‖w‖ := by linarith
    refine (borelCaratheodory_zero hM hJDiff hJImage hR hwBig hJ0).trans ?_
    apply (div_le_iff₀ hDpos).mpr
    nlinarith [mul_nonneg hM.le (sub_nonneg.mpr hSmall)]
  have hCauchy := norm_deriv_le_of_forall_mem_sphere_norm_le hRadius hLocalDiff hLocalBound
  have hzBig : z ∈ ball (0 : ℂ) (9 / 10) :=
    mem_ball_zero_iff.mpr (hz.trans_lt (by norm_num))
  rw [(hJDeriv z hzBig).deriv] at hCauchy
  calc
    _ ≤ (6 * M) / (1 / 5 : ℝ) := hCauchy
    _ = _ := by ring


def charge (r : ℝ) := -Real.log r

def cost (r : ℝ) (u : ℝ) := (1-r^2) / (u * (1 - r * (467/1000)))

open MeromorphicOn in
theorem budget {f : ℂ → ℂ} {B : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) 1)) (hf0 : f 0 = 1) (hB : 2 ≤ B)
    (hfB : ∀ w ∈ sphere (0 : ℂ) 1, ‖f w‖ ≤ B) :
    ∃ (Z : Finset ℂ) (m : ℂ → ℕ),
      (∀ ρ ∈ Z, f ρ = 0 ∧ 0 < ‖ρ‖ ∧ ‖ρ‖ ≤ 9/10) ∧
      let W := ∑ ρ ∈ Z, (m ρ:ℝ) * charge ‖ρ‖
      W ≤ Real.log B ∧
      ∀ z : ℂ, ‖z‖ ≤ 467/1000 → f z ≠ 0 →
        ‖logDeriv f z‖ ≤ 30 * (Real.log B - W) +
          ∑ ρ ∈ Z, (m ρ:ℝ) * cost ‖ρ‖ ‖z-ρ‖ := by
  classical
  let U := closedBall (0 : ℂ) 1
  let V := closedBall (0 : ℂ) (9 / 10)
  let W := closedBall (0 : ℂ) (1)
  have hVU : V ⊆ U := closedBall_subset_closedBall (by norm_num)
  have hWU : W ⊆ U := closedBall_subset_closedBall (by norm_num)
  have hVW : V ⊆ W := closedBall_subset_closedBall (by norm_num)
  have h0U : (0 : ℂ) ∈ U := mem_closedBall_self (by norm_num)
  have hf0NZ : f 0 ≠ 0 := by rw [hf0]; exact one_ne_zero
  have hFinA (z : ℂ) (hz : z ∈ U) : analyticOrderAt f z ≠ ⊤ :=
    hf.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall _ _).isPreconnected h0U hz
      (by simp [(hf 0 h0U).analyticOrderAt_eq_zero.mpr hf0NZ])
  have hFinM (z : ℂ) (hz : z ∈ U) : meromorphicOrderAt f z ≠ ⊤ := by
    rw [(hf z hz).meromorphicOrderAt_eq]
    lift analyticOrderAt f z to ℕ using hFinA z hz with n hn
    simp
  let D := divisor f V
  have hDfin : (D : ℂ → ℤ).HasFiniteSupport := D.finiteSupport (isCompact_closedBall ..)
  let Z := hDfin.toFinset
  have hSupport : V ∩ f ⁻¹' {0} = Function.support D :=
    (hf.mono hVU).meromorphicNFOn.zero_set_eq_divisor_support (fun v => hFinM v (hVU v.2))
  have hZeq : (↑Z : Set ℂ) = {ρ ∈ V | f ρ = 0} := by
    rw [show (↑Z : Set ℂ) = Function.support D from hDfin.coe_toFinset, ← hSupport]
    rfl
  have hρV (ρ : ℂ) (hρ : ρ ∈ Z) : ρ ∈ V := D.supportWithinDomain (hDfin.mem_toFinset.mp hρ)
  have hm (ρ : ℂ) (hρ : ρ ∈ Z) : D ρ = (analyticOrderNatAt f ρ : ℤ) := by
    change divisor f V ρ = _
    rw [(hf.mono hVU).divisor_apply (hρV ρ hρ), ← Nat.cast_analyticOrderNatAt (hFinA ρ (hVU (hρV ρ hρ)))]
    simp
  obtain ⟨g, hg, hgNZ, hFactor⟩ := factor_inner_divisor hVU (isCompact_closedBall ..) hf hFinM
  let P : ℂ → ℂ := fun w => ∏ ρ ∈ Z, (w - ρ) ^ analyticOrderNatAt f ρ
  have hProd : (∏ᶠ ρ, (· - ρ) ^ D ρ) = P := by
    have hDiff : (fun ρ : ℂ => (· - ρ) ^ D ρ).mulSupport ⊆ Z := by
      intro ρ hρ
      refine hDfin.mem_toFinset.mpr ?_
      by_contra hOutside
      have hD0 : D ρ = 0 := by simpa only [Function.mem_support, not_not] using hOutside
      exact hρ (by simp [hD0])
    rw [finprod_eq_prod_of_mulSupport_subset _ hDiff]
    funext w
    rw [Finset.prod_apply]
    exact Finset.prod_congr rfl fun ρ hρ => by simp [hm ρ hρ]
  have hFac : EqOn f (P * g) (U \ Function.support D) := by
    simpa only [← hProd] using hFactor

  let H := fun w : ℂ => ∏ ρ ∈ Z, (1 - conj ρ * w) ^ analyticOrderNatAt f ρ
  have hρN (ρ : ℂ) (hρ : ρ ∈ Z) : ‖ρ‖ ≤ 9/10 := by
    simpa only [V, mem_closedBall_iff_norm, sub_zero] using hρV ρ hρ
  have hden (w : ℂ) (hw : w ∈ U) (ρ : ℂ) (hρ : ρ ∈ Z) :
      (1:ℝ)/10 ≤ ‖1 - conj ρ * w‖ := by
    refine le_trans ?_ (norm_sub_norm_le _ _)
    rw [norm_one, norm_mul, norm_conj]
    have hw1 : ‖w‖ ≤ 1 := by simpa only [U, mem_closedBall_iff_norm, sub_zero] using hw
    linarith only [mul_le_mul (hρN ρ hρ) hw1 (norm_nonneg _) (by norm_num)]
  have hdH (w : ℂ) : DifferentiableAt ℂ H w :=
    DifferentiableAt.fun_finsetProd fun ρ _ =>
      ((differentiableAt_const _).sub (differentiableAt_id.const_mul _)).pow _
  have hnH (w : ℂ) (hw : w ∈ U) : H w ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun ρ hρ =>
      pow_ne_zero _ (norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/10).trans_le (hden w hw ρ hρ)))
  let G := fun w : ℂ => H w * g w
  have haG : AnalyticOnNhd ℂ G U := fun w hw =>
    (Differentiable.analyticAt hdH w).mul (hg w hw)
  have hnG (w : ℂ) (hw : w ∈ V) : G w ≠ 0 := mul_ne_zero (hnH w (hVU hw)) (hgNZ w hw)
  have hOuter (w : ℂ) (hw : w ∈ sphere (0 : ℂ) 1) : ‖G w‖ ≤ B := by
    have hwNorm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
    have hwU : w ∈ U := sphere_subset_closedBall hw
    have hwNot : w ∉ Function.support D := by
      intro hwD
      exact (hρN w (hDfin.mem_toFinset.mpr hwD)).not_gt (by linarith)
    have hEq : f w = P w * g w := hFac ⟨hwU, hwNot⟩
    have he := hfB w hw
    rw [hEq, norm_mul] at he
    simp only [G, H, norm_mul, norm_prod, norm_pow, reflected_norm hwNorm]
    simpa only [P,norm_prod,norm_pow] using he
  have hMax (w : ℂ) (hw : w ∈ W) : ‖G w‖ ≤ B := by
    apply norm_le_of_forall_mem_frontier_norm_le (U := W) isBounded_closedBall
    · apply DifferentiableOn.diffContOnCl
      simpa only [W, closure_closedBall] using (haG.mono hWU).differentiableOn
    · simpa only [W, frontier_closedBall'] using hOuter
    · simpa only [W, closure_closedBall] using hw
  have h0Not : (0 : ℂ) ∉ Function.support D := by
    rw [← hSupport]
    simp [hf0]
  have hP0 : ‖P 0‖ ≤ 1 := by
    simp only [P, norm_prod, norm_pow, zero_sub, norm_neg]
    refine Finset.prod_le_one₀ (fun _ _ => by positivity) fun ρ hρ => ?_
    have hρN : ‖ρ‖ ≤ 9 / 10 := by
      simpa only [V, mem_closedBall_iff_norm, sub_zero] using hρV ρ hρ
    exact pow_le_one₀ (norm_nonneg _) (hρN.trans (by norm_num))
  have hG0 : 1 ≤ ‖g 0‖ := by
    have hFactor0 : f 0 = P 0 * g 0 := hFac ⟨h0U, h0Not⟩
    calc
      1 = ‖f 0‖ := by simp [hf0]
      _ = ‖P 0‖ * ‖g 0‖ := by rw [hFactor0, norm_mul]
      _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hP0 (norm_nonneg _)
  have _hLogB : 0 < Real.log B := Real.log_pos (by linarith)


  let m := analyticOrderNatAt f
  let D₀ := ∑ ρ ∈ Z, (m ρ:ℝ) * charge ‖ρ‖
  have hn' : ∀ ρ ∈ Z, ρ ≠ 0 := by
    rintro ρ hρ rfl
    exact h0Not (hDfin.mem_toFinset.mp hρ)
  have hbound : ‖g 0‖ ≤ B := by simpa [G,H] using hMax 0 h0U
  have hD₀ : D₀ = Real.log ‖g 0‖ := by
    have hFactor0 : f 0 = P 0 * g 0 := hFac ⟨h0U, h0Not⟩
    have hp : 1 = ‖P 0‖ * ‖g 0‖ := by rw [← norm_mul, ← hFactor0, hf0, norm_one]
    have hn : ‖P 0‖ ≠ 0 := fun e => by rw [e, zero_mul] at hp; norm_num at hp
    have he := congrArg Real.log hp
    rw [Real.log_one,Real.log_mul hn (zero_lt_one.trans_le hG0).ne'] at he
    simp only [P, norm_prod, norm_pow, zero_sub, norm_neg] at he
    rw [Real.log_prod (fun ρ hρ => pow_ne_zero _ (norm_ne_zero_iff.mpr (hn' ρ hρ)))] at he
    simp only [Real.log_pow] at he
    simp only [D₀,m,charge,mul_neg,Finset.sum_neg_distrib]
    linarith
  have hle : D₀ ≤ Real.log B := hD₀.trans_le (Real.log_le_log (by linarith) hbound)
  refine ⟨Z,m,?_,hle,?_⟩
  · intro ρ hρ
    have ht := hρ
    rw [← Finset.mem_coe, hZeq] at ht
    exact ⟨ht.2,norm_pos_iff.mpr (hn' ρ hρ),hρN ρ hρ⟩
  · intro z hz hfz
    have hzI : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hz.trans_lt (by norm_num))
    have hzNot : z ∉ Function.support D := by
      rw [← hSupport]
      simp [hfz]
    have hLocal : f =ᶠ[𝓝 z] fun w => P w * g w := by
      filter_upwards [(isOpen_ball.sdiff hDfin.isClosed).mem_nhds ⟨hzI, hzNot⟩] with w hw
      exact hFac ⟨ball_subset_closedBall hw.1, hw.2⟩
    have hfacZ : f z = P z * g z := hLocal.eq_of_nhds
    have hPZ : P z ≠ 0 := fun h => hfz (by simp [hfacZ, h])
    have hGZ : g z ≠ 0 := fun h => hfz (by simp [hfacZ, h])
    have hdP : DifferentiableAt ℂ P z := DifferentiableAt.fun_finsetProd fun ρ _ =>
      ((differentiable_id.sub_const ρ).differentiableAt).pow _
    have hFrac : logDeriv f z = logDeriv P z + logDeriv g z := by
      have hEq : logDeriv f z = logDeriv (fun w => P w * g w) z := by
        simp only [logDeriv_apply, hLocal.deriv_eq, hfacZ]
      rw [hEq]
      exact logDeriv_mul z hPZ hGZ hdP (hg z (ball_subset_closedBall hzI)).differentiableAt
    have hNonzero (ρ : ℂ) (hρ : ρ ∈ Z) : z ≠ ρ := by
      intro h
      have hρD : ρ ∈ Function.support D := hDfin.mem_toFinset.mp hρ
      exact hzNot (h ▸ hρD)
    rw [hFrac, show logDeriv P z = _ from logDeriv_finset_zeroFactors hNonzero]

    have hzu := ball_subset_closedBall hzI
    have hHG : logDeriv G z = logDeriv H z + logDeriv g z :=
      logDeriv_mul z (hnH z hzu) hGZ (hdH z) (hg z hzu).differentiableAt


    have hlg : ‖logDeriv G z‖ ≤ 30 * (Real.log B - D₀) := by
      by_contra! h
      let ε := (‖logDeriv G z‖ / 30 - (Real.log B - D₀)) / 2
      have hp : 0 < ε := by unfold ε; linarith only [h]
      have hReg (w : ℂ) (hw : w ∈ ball (0 : ℂ) (9 / 10)) :
          Real.log ‖G w‖ - Real.log ‖G 0‖ ≤ Real.log B - D₀ + ε := by
        have hwV := ball_subset_closedBall hw
        have hL := Real.log_le_log (norm_pos_iff.mpr (hnG w hwV)) (hMax w (hVW hwV))
        rw [show G 0 = g 0 by simp [G,H], hD₀]
        linarith only [hL,hp]
      have hb := norm_logDeriv_of_zeroFree_ball (by linarith only [hle,hp] :
        0 < Real.log B - D₀ + ε) (haG.mono (ball_subset_closedBall.trans hVU))
        (fun w hw => hnG w (ball_subset_closedBall hw)) hReg (hz.trans (by norm_num))
      unfold ε at hb
      linarith only [h,hb]
    rw [show logDeriv g z = logDeriv G z - logDeriv H z by rw [hHG]; ring,
      show ∀ a b c : ℂ, a + (b-c) = b + (a-c) by intros; ring]
    refine (norm_add_le _ _).trans (add_le_add hlg ?_)
    have hd (ρ : ℂ) : HasDerivAt (fun w : ℂ => 1 - conj ρ * w) (-conj ρ) z := by
      simpa using ((hasDerivAt_id' z).const_mul (conj ρ)).const_sub 1
    have hpr : H = ∏ ρ ∈ Z, (fun w : ℂ => (1 - conj ρ * w) ^ analyticOrderNatAt f ρ) := by
      funext w; rw [Finset.prod_apply]
    rw [hpr, logDeriv_prod (f := fun ρ w => (1 - conj ρ * w) ^ analyticOrderNatAt f ρ)
      (fun ρ hρ => pow_ne_zero _ (norm_pos_iff.mp
        ((by norm_num : (0:ℝ) < 1/10).trans_le (hden z hzu ρ hρ))))
      (fun ρ _ => (hd ρ).differentiableAt.pow _),← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ => ?_)
    have h1 := sub_ne_zero.mpr (hNonzero ρ hρ)
    have h2 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/10) (hden z hzu ρ hρ))
    have h3 : 0 ≤ 1-‖ρ‖^2 := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _)
      ((hρN _ hρ).trans (by norm_num)))
    rw [logDeriv_fun_pow (hd ρ).differentiableAt, logDeriv_apply, (hd ρ).deriv]
    change ‖(m ρ:ℂ) / (z-ρ) - m ρ * (-conj ρ / (1-conj ρ*z))‖ ≤ _
    rw [show (m ρ:ℂ) / (z-ρ) - m ρ * (-conj ρ / (1-conj ρ*z)) =
        m ρ * ((1 - ρ*conj ρ)/((z-ρ)*(1-conj ρ*z))) by
          rw [div_mul_eq_div_div, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc,
            eq_div_iff h2, sub_mul, div_mul_cancel₀ _ h2]
          field_simp [h1]
          ring,
      mul_conj,Complex.normSq_eq_norm_sq, ← Complex.ofReal_one,
      ← Complex.ofReal_sub,norm_mul,Complex.norm_natCast,norm_div,
      Complex.norm_of_nonneg h3,norm_mul,cost]
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left h3
      (mul_pos (norm_pos_iff.mpr h1) (by linarith [hρN ρ hρ]))
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))) (by positivity)
    refine le_trans ?_ (norm_sub_norm_le _ _)
    rw [ofReal_one,norm_one,norm_mul,norm_conj]
    gcongr

end
end GRHSynthesisV2.Ternary
