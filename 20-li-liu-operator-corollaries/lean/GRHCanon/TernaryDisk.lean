module

/- Adapts GRHApex.TernaryDisk (Apache-2.0). The extra factors have modulus
   equal to that of the pole polynomial on the unit circle. This keeps
   the growth bound unchanged after the zeros have been divided out. -/
public import GRHApex.TernaryDisk

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHCanon.Ternary
open scoped BigOperators Topology ComplexConjugate
open Complex Filter Metric Set GRHPillars.DiskLog
noncomputable section

theorem reflected_norm {w : ℂ} (hw : ‖w‖ = 1) (ρ : ℂ) :
    ‖1 - conj ρ * w‖ = ‖w - ρ‖ := by
  have hc : conj w * w = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
    norm_num
  rw [show 1 - conj ρ * w = conj (w - ρ) * w by rw [map_sub, sub_mul, hc],
    norm_mul, Complex.norm_conj, hw, mul_one]

open MeromorphicOn in
/-- Landau's approximation by simple poles in a normalized unit disk. Jensen's inequality
bounds the sum weighted by distance to the boundary. The remaining analytic factor is controlled on the smaller disk. -/
theorem logDeriv_local_unit {f : ℂ → ℂ} {B : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) 1)) (hf0 : f 0 = 1) (hB : 2 ≤ B)
    (hfB : ∀ w ∈ sphere (0 : ℂ) (1), ‖f w‖ ≤ B) :
    ∃ Z : Finset ℂ,
      (↑Z = {ρ ∈ closedBall (0 : ℂ) (9 / 10) | f ρ = 0}) ∧
      ((∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * (1-‖ρ‖)) ≤ Real.log B) ∧
      ∀ z : ℂ, ‖z‖ ≤ 4 / 5 → f z ≠ 0 →
        ‖logDeriv f z - ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (z - ρ)‖ ≤
          780 * Real.log B := by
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
  let K := ∑ ρ ∈ Z, analyticOrderNatAt f ρ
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
  have hLogB : 0 < Real.log B := Real.log_pos (by linarith)

  have hCount : (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * (1-‖ρ‖)) ≤ Real.log B := by
    have hFactor0 : f 0 = P 0 * g 0 := hFac ⟨h0U, h0Not⟩
    have hp : 1 = ‖P 0‖ * ‖g 0‖ := by rw [← norm_mul, ← hFactor0, hf0, norm_one]
    have hn : ‖P 0‖ ≠ 0 := fun e => by rw [e, zero_mul] at hp; norm_num at hp
    have hn' : ∀ ρ ∈ Z, ρ ≠ 0 := by
      rintro ρ hρ rfl
      exact h0Not (hDfin.mem_toFinset.mp hρ)
    have hbound : ‖g 0‖ ≤ B := by simpa [G,H] using hMax 0 h0U
    have hh := Real.log_le_log (zero_lt_one.trans_le hG0) hbound
    have he := congrArg Real.log hp
    rw [Real.log_one,Real.log_mul hn (zero_lt_one.trans_le hG0).ne'] at he
    simp only [P, norm_prod, norm_pow, zero_sub, norm_neg] at he
    rw [Real.log_prod (fun ρ hρ => pow_ne_zero _ (norm_ne_zero_iff.mpr (hn' ρ hρ)))] at he
    simp only [Real.log_pow] at he
    refine le_trans (b := ∑ ρ ∈ Z, -((analyticOrderNatAt f ρ : ℝ) * Real.log ‖ρ‖)) ?_ ?_
    · refine Finset.sum_le_sum fun ρ hρ => ?_
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left
        (by linarith only [Real.log_le_sub_one_of_pos (norm_pos_iff.mpr (hn' ρ hρ))])
        (by positivity)
    rw [Finset.sum_neg_distrib]
    linarith only [he,hh]
  have hK : (K:ℝ) ≤ 10 * Real.log B := by
    unfold K
    rw [Nat.cast_sum]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hCount (by norm_num : (0:ℝ) ≤ 10))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ρ hρ => ?_
    linarith only [mul_le_mul_of_nonneg_left (hρN ρ hρ)
      (Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt f ρ))]
  have hReg (w : ℂ) (hw : w ∈ ball (0 : ℂ) (9 / 10)) :
      Real.log ‖G w‖ - Real.log ‖G 0‖ ≤ Real.log B := by
    have hwV := ball_subset_closedBall hw
    have hL := Real.log_le_log (norm_pos_iff.mpr (hnG w hwV)) (hMax w (hVW hwV))
    have hz : G 0 = g 0 := by simp [G, H]
    rw [hz]
    linarith [Real.log_nonneg hG0]
  refine ⟨Z, hZeq, ?_, ?_⟩
  · exact hCount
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
    rw [hFrac, show logDeriv P z = _ from logDeriv_finset_zeroFactors hNonzero, add_sub_cancel_left]

    have hzu := ball_subset_closedBall hzI
    have hHG : logDeriv G z = logDeriv H z + logDeriv g z :=
      logDeriv_mul z (hnH z hzu) hGZ (hdH z) (hg z hzu).differentiableAt
    have hlg := GRHApex.Ternary.norm_logDeriv_of_zeroFree_ball hLogB
      (haG.mono (ball_subset_closedBall.trans hVU))
      (fun w hw => hnG w (ball_subset_closedBall hw)) hReg hz
    have hlh : ‖logDeriv H z‖ ≤ 100 * Real.log B := by
      have hd (ρ : ℂ) : HasDerivAt (fun w : ℂ => 1 - conj ρ * w) (-conj ρ) z := by
        simpa using ((hasDerivAt_id' z).const_mul (conj ρ)).const_sub 1
      have hpr : H = ∏ ρ ∈ Z, (fun w : ℂ => (1 - conj ρ * w) ^ analyticOrderNatAt f ρ) := by
        funext w; rw [Finset.prod_apply]
      rw [hpr, logDeriv_prod (f := fun ρ w => (1 - conj ρ * w) ^ analyticOrderNatAt f ρ)
        (fun ρ hρ => pow_ne_zero _ (norm_pos_iff.mp
          ((by norm_num : (0:ℝ) < 1/10).trans_le (hden z hzu ρ hρ))))
        (fun ρ _ => (hd ρ).differentiableAt.pow _)]
      refine (norm_sum_le _ _).trans (le_trans
        (b := ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * 10) ?_ ?_)
      · refine Finset.sum_le_sum fun ρ hρ => ?_
        rw [logDeriv_fun_pow (hd ρ).differentiableAt, logDeriv_apply, (hd ρ).deriv,
          norm_mul, Complex.norm_natCast, norm_div, norm_neg, norm_conj]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hb := hden z hzu ρ hρ
        rw [div_le_iff₀ (by linarith)]
        linarith only [hb, hρN ρ hρ]
      rw [← Finset.sum_mul, ← Nat.cast_sum]
      change (K:ℝ) * 10 ≤ _
      linarith
    rw [show logDeriv g z = logDeriv G z - logDeriv H z by rw [hHG]; ring]
    exact (norm_sub_le _ _).trans (by linarith only [hlg, hlh])

/-- Landau's approximation on an arbitrary closed disk, obtained by affine scaling of the
normalized unit-disk statement. -/
theorem logDeriv_local_disk {f : ℂ → ℂ} {c : ℂ} {R B : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hf0 : f c ≠ 0) (hB : 2 ≤ B)
    (hfB : ∀ w ∈ closedBall c (1 * R), ‖f w‖ ≤ B * ‖f c‖) :
    ∃ Z : Finset ℂ,
      (↑Z = {ρ ∈ closedBall c (9 / 10 * R) | f ρ = 0}) ∧
      ((∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * (1-‖ρ-c‖/R)) ≤ Real.log B) ∧
      ∀ s ∈ closedBall c (4 / 5 * R), f s ≠ 0 →
        ‖logDeriv f s - ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ)‖ ≤
          780 / R * Real.log B := by
  let A : ℂ → ℂ := fun w => c + (R : ℂ) * w
  let G : ℂ → ℂ := fun w => (f c)⁻¹ * f (A w)
  have hRC : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR.ne'
  have hAanalytic (w : ℂ) : AnalyticAt ℂ A w :=
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have hADeriv (w : ℂ) : deriv A w = (R : ℂ) := by
    simp [A]
  have hAinj : Function.Injective A := by
    intro z w hEq
    change c + (R : ℂ) * z = c + (R : ℂ) * w at hEq
    exact mul_left_cancel₀ hRC (add_left_cancel hEq)
  have hANorm (w : ℂ) : ‖A w - c‖ = R * ‖w‖ := by
    simp only [A, add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hR.le]
  have hAInv (s : ℂ) : A ((s - c) / (R : ℂ)) = s := by
    simp only [A]
    field_simp [hRC]
    ring
  have hAMem {w : ℂ} {r : ℝ} (hw : ‖w‖ ≤ r) : A w ∈ closedBall c (r * R) := by
    rw [mem_closedBall_iff_norm, hANorm]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hw hR.le
  have hInvNorm {s : ℂ} {r : ℝ} (hs : s ∈ closedBall c (r * R)) :
      ‖(s - c) / (R : ℂ)‖ ≤ r := by
    rw [mem_closedBall_iff_norm] at hs
    rw [norm_div, Complex.norm_of_nonneg hR.le]
    exact (div_le_iff₀ hR).mpr hs
  have hAMemOne {w : ℂ} (hw : ‖w‖ ≤ 1) : A w ∈ closedBall c R := by
    simpa only [one_mul] using hAMem hw
  have hGanalytic : AnalyticOnNhd ℂ G (closedBall (0 : ℂ) 1) := by
    intro w hw
    have hwNorm : ‖w‖ ≤ 1 := by simpa only [mem_closedBall_iff_norm, sub_zero] using hw
    exact analyticAt_const.mul ((hf (A w) (hAMemOne hwNorm)).comp (hAanalytic w))
  have hG0 : G 0 = 1 := by simp [G, A, hf0]
  have hGBound (w : ℂ) (hw : w ∈ sphere (0 : ℂ) (1)) : ‖G w‖ ≤ B := by
    have hwNorm : ‖w‖ ≤ 1 := (mem_sphere_zero_iff_norm.mp hw).le
    have hNormPos := norm_pos_iff.mpr hf0
    calc
      _ = ‖f c‖⁻¹ * ‖f (A w)‖ := by simp only [G, norm_mul, norm_inv]
      _ ≤ ‖f c‖⁻¹ * (B * ‖f c‖) := mul_le_mul_of_nonneg_left (hfB (A w) (hAMem hwNorm))
        (inv_nonneg.mpr hNormPos.le)
      _ = B := by rw [mul_comm B, ← mul_assoc, inv_mul_cancel₀ hNormPos.ne', one_mul]
  have hOrd (w : ℂ) (hw : ‖w‖ ≤ 1) :
      analyticOrderNatAt G w = analyticOrderNatAt f (A w) := by
    have hComp : AnalyticAt ℂ (f ∘ A) w := (hf (A w) (hAMemOne hw)).comp (hAanalytic w)
    calc
      _ = analyticOrderNatAt (f ∘ A) w := analyticOrderNatAt_fun_const_mul hComp (inv_ne_zero hf0)
      _ = _ := by
        unfold analyticOrderNatAt
        rw [analyticOrderAt_comp_of_deriv_ne_zero (hAanalytic w) (by rw [hADeriv]; exact hRC)]
  obtain ⟨Z₀, hZ₀, hCount, hBound⟩ := logDeriv_local_unit hGanalytic hG0 hB hGBound
  have hZero (w : ℂ) : w ∈ Z₀ ↔ ‖w‖ ≤ 9 / 10 ∧ f (A w) = 0 := by
    change w ∈ (↑Z₀ : Set ℂ) ↔ _
    rw [hZ₀]
    simp [G, hf0]
  have hZeroNorm (w : ℂ) (hw : w ∈ Z₀) : ‖w‖ ≤ 1 :=
    ((hZero w).mp hw).1.trans (by norm_num)
  let embedding : ℂ ↪ ℂ := ⟨A, hAinj⟩
  let Z := Z₀.map embedding
  refine ⟨Z, ?_, ?_, ?_⟩
  · ext ρ
    change ρ ∈ Z ↔ ρ ∈ closedBall c (9 / 10 * R) ∧ f ρ = 0
    simp only [Z, Finset.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨hwNorm, hwZero⟩ := (hZero w).mp hw
      exact ⟨hAMem hwNorm, hwZero⟩
    · rintro ⟨hρ, hρZero⟩
      refine ⟨(ρ - c) / (R : ℂ), (hZero _).mpr ⟨hInvNorm hρ, ?_⟩, hAInv ρ⟩
      rwa [hAInv]
  · simp only [Z, Finset.sum_map]
    refine le_trans (le_of_eq ?_) hCount
    refine Finset.sum_congr rfl fun w hw => ?_
    change (analyticOrderNatAt f (A w) : ℝ) * (1-‖A w-c‖/R) = _
    rw [← hOrd w (hZeroNorm w hw),hANorm, mul_div_cancel_left₀ _ hR.ne']
  · intro s hs hfs
    let w := (s - c) / (R : ℂ)
    have hAw : A w = s := hAInv s
    have hw : ‖w‖ ≤ 4 / 5 := hInvNorm hs
    have hw₁ : ‖w‖ ≤ 1 := hw.trans (by norm_num)
    have hGw : G w ≠ 0 := by simp [G, hAw, hf0, hfs]
    have hG := hBound w hw hGw
    have hLD : logDeriv G w = (R : ℂ) * logDeriv f s := by
      calc
        _ = logDeriv (f ∘ A) w := logDeriv_const_mul w _ (inv_ne_zero hf0)
        _ = _ := by
          rw [logDeriv_comp (hf (A w) (hAMemOne hw₁)).differentiableAt
            (hAanalytic w).differentiableAt, hADeriv, hAw, mul_comm]
    have hLDF : logDeriv f s = (R : ℂ)⁻¹ * logDeriv G w := by
      rw [hLD, ← mul_assoc, inv_mul_cancel₀ hRC, one_mul]
    have hTerms : (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ)) =
        (R : ℂ)⁻¹ * ∑ u ∈ Z₀, (analyticOrderNatAt G u : ℂ) / (w - u) := by
      simp only [Z, Finset.sum_map, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      change (analyticOrderNatAt f (A u) : ℂ) / (s - A u) = _
      rw [← hOrd u (hZeroNorm u hu)]
      have hShift : s - A u = (R : ℂ) * (w - u) := by
        rw [← hAw]
        simp only [A]
        ring
      calc
        _ = ((analyticOrderNatAt G u : ℂ) / (w - u)) / (R : ℂ) := by
          rw [hShift, div_div, mul_comm]
        _ = _ := div_eq_inv_mul _ _
    rw [hLDF, hTerms, ← mul_sub, norm_mul, norm_inv, Complex.norm_of_nonneg hR.le]
    calc
      _ ≤ R⁻¹ * (780 * Real.log B) := mul_le_mul_of_nonneg_left hG (inv_nonneg.mpr hR.le)
      _ = _ := by ring

end
end GRHCanon.Ternary
