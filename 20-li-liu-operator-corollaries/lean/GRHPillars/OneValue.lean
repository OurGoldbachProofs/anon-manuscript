module

public import GRHPillars.OneDisk

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars
noncomputable section
open Complex DirichletCharacter Contour Metric Set Filter
open scoped Topology

namespace AtOne

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Integrate a single normalized logarithm over a distance reciprocal to
the derivative scale. This avoids any branch choice at the two endpoints. -/
theorem variation (hg : PrimitiveGRH) (hq : 2 ≤ q) (hχ : χ ≠ 1)
    {n : ℕ} (hn : Real.log (3 * (q : ℝ)) ≤ (5/4) ^ n) :
    |Real.log ‖χ.LFunction 1‖ -
      Real.log ‖χ.LFunction ((1+((n:ℝ)+2)⁻¹ : ℝ) : ℂ)‖| ≤ cost := by
  let m := (n:ℝ) + 2
  let d := m⁻¹
  have hm : 2 ≤ m := le_add_of_nonneg_left (by positivity)
  have hp : 0 < m := by linarith
  have hd : 0 < d := by unfold d; positivity
  have hu : d ≤ 1 := (inv_le_one₀ hp).mpr (by linarith)
  let g := χ.LFunction ∘ (fun z : ℂ => 2+z)
  have ha : AnalyticOnNhd ℂ g (ball 0 (3/2)) := by
    intro z _
    exact ((differentiable_LFunction hχ).analyticAt (2+z)).comp
      (analyticAt_const.add analyticAt_id)
  have hz : ∀ z ∈ ball (0:ℂ) (3/2), g z ≠ 0 := by
    intro z hz
    have hs : 1/2 < (2+z).re := by
      norm_num
      linarith [mem_ball_zero_iff.mp hz, neg_le_abs z.re, abs_re_le_norm z]
    simpa only [g, Function.comp_apply, regularizedL, ite_eq_right hχ] using
      regularizedL_ne χ (all_of_primitive hg) hs
  obtain ⟨J,_,hJ,hRe⟩ := DiskLog.exists_normalizedLog_on_ball
    (by norm_num : (0:ℝ) < 3/2) ha hz
  have hsub : closedBall (0:ℂ) 1 ⊆ ball 0 (3/2) := closedBall_subset_ball (by norm_num)
  have hdiff (z : ℂ) (hz : z ∈ closedBall (0:ℂ) 1) : DifferentiableAt ℂ J z :=
    (hJ z (hsub hz)).differentiableAt
  have hbd (z : ℂ) (hz : z ∈ closedBall (0:ℂ) 1) : ‖deriv J z‖ ≤ cost * m := by
    rw [(hJ z (hsub hz)).deriv, show logDeriv g z = logDeriv χ.LFunction (2+z) by
      unfold g
      rw [logDeriv_comp (differentiable_LFunction hχ _) (by fun_prop)]
      simp]
    exact derivative_disk χ hg hq hχ hn (mem_closedBall_zero_iff.mp hz)
  let u := ((d-1 : ℝ) : ℂ)
  let v : ℂ := -1
  have hu' : u ∈ closedBall (0:ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hv : v ∈ closedBall (0:ℂ) 1 := by simp [v]
  have hnorm : ‖v-u‖ = d := by
    rw [show v-u = -(d:ℂ) by simp [v,u]; ring, norm_neg, Complex.norm_of_nonneg hd.le]
  have hgr := (convex_closedBall (0:ℂ) (1:ℝ)).norm_image_sub_le_of_norm_deriv_le
    hdiff hbd hu' hv
  rw [hnorm, mul_assoc, show m * d = 1 from mul_inv_cancel₀ hp.ne', mul_one] at hgr
  have h := (abs_re_le_norm (J v-J u)).trans hgr
  rw [sub_re, hRe v (hsub hv), hRe u (hsub hu'), sub_sub_sub_cancel_right] at h
  have hgv : g v = χ.LFunction 1 := by norm_num [g,v]
  have hgu : g u = χ.LFunction ((1+d : ℝ) : ℂ) := by
    simp only [g, u, Function.comp_apply, ofReal_sub, ofReal_add, ofReal_one]
    congr 1
    ring
  rw [hgv,hgu] at h
  exact h

theorem compare_logs {a b K : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : |Real.log a - Real.log b| ≤ cost) (h₁ : b ≤ K) (h₂ : b⁻¹ ≤ K) :
    a ≤ Real.exp cost * K ∧ a⁻¹ ≤ Real.exp cost * K := by
  have h₃ := Real.exp_le_exp.mpr ((abs_le.mp h).2)
  have h₄ := Real.exp_le_exp.mpr (show Real.log b - Real.log a ≤ cost by
    linarith [(abs_le.mp h).1])
  rw [Real.exp_sub, Real.exp_log ha, Real.exp_log hb] at h₃ h₄
  constructor
  · exact ((div_le_iff₀ hb).mp h₃).trans (mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le)
  · have he : a⁻¹ = b/a * b⁻¹ := by field_simp
    rw [he]
    exact mul_le_mul h₄ h₂ (by positivity) (Real.exp_pos _).le

theorem common_bound (hg : PrimitiveGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 2 ≤ q → ∀ [NeZero q] (χ : DirichletCharacter ℂ q),
      χ ≠ 1 → ‖χ.LFunction 1‖ ≤ C * Real.log (Real.log (3 * (q : ℝ))) ∧
        ‖χ.LFunction 1‖⁻¹ ≤ C * Real.log (Real.log (3 * (q : ℝ))) := by
  obtain ⟨D,hD,h⟩ := exponent
  refine ⟨Real.exp cost * 225 * D, by positivity, ?_⟩
  intro q hq _ χ hχ
  obtain ⟨n,h₁,h₂⟩ := h q hq
  let m := (n:ℝ)+2
  have hp : 0 < m := by unfold m; positivity
  have hd : 0 < m⁻¹ := by positivity
  have hu : m⁻¹ ≤ 1 := (inv_le_one₀ hp).mpr (by unfold m; linarith)
  have hZ := zeta_pole_bound hd hu
  rw [inv_inv] at hZ
  have hx : 1 < 1 + m⁻¹ := by linarith
  obtain ⟨hL,hi⟩ := values_le_zeta χ hx
  rw [norm_inv] at hi
  have hA := norm_pos_iff.mpr (χ.LFunction_apply_one_ne_zero hχ)
  have hB := norm_pos_iff.mpr (χ.LFunction_ne_zero_of_one_le_re
    (s := ((1 + m⁻¹ : ℝ) : ℂ)) (Or.inl hχ) hx.le)
  obtain ⟨hf,hg'⟩ := compare_logs hA hB (variation χ hg hq hχ h₂) (hL.trans hZ) (hi.trans hZ)
  have hfinal : Real.exp cost * (225 * m) ≤
      Real.exp cost * 225 * D * Real.log (Real.log (3 * (q : ℝ))) := by
    rw [← mul_assoc, mul_assoc _ D]
    exact mul_le_mul_of_nonneg_left h₁ (by positivity)
  exact ⟨hf.trans hfinal,hg'.trans hfinal⟩

end AtOne

/-- Littlewood's two-sided order bounds, uniform in every nonprincipal
character, including those induced from smaller moduli. -/
theorem littlewood_L_one (hg : PrimitiveGRH) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ q : ℕ, 2 ≤ q → ∀ [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        c₁ / Real.log (Real.log (3 * (q : ℝ))) ≤ ‖χ.LFunction 1‖ ∧
        ‖χ.LFunction 1‖ ≤ c₂ * Real.log (Real.log (3 * (q : ℝ))) := by
  obtain ⟨C,hC,h⟩ := AtOne.common_bound hg
  refine ⟨C⁻¹,C,by positivity,hC,?_⟩
  intro q hq _ χ hχ
  obtain ⟨hf,hi⟩ := h q hq χ hχ
  have hp := Real.log_pos (AtOne.log_lower hq)
  have hn := norm_pos_iff.mpr (χ.LFunction_apply_one_ne_zero hχ)
  refine ⟨?_,hf⟩
  rw [div_eq_mul_inv, ← mul_inv, inv_le_comm₀ (by positivity) hn]
  exact hi

namespace AtOne

/-- The hypothesis on the character is empty at modulus two. -/
theorem modulus_two (χ : DirichletCharacter ℂ 2) : χ = 1 := by
  have h := card_eq_totient_of_hasEnoughRootsOfUnity ℂ 2
  rw [Nat.totient_two] at h
  exact (Nat.card_eq_one_iff_unique.mp h).1.elim _ _

/-- At modulus three there is exactly one applicable character. -/
theorem modulus_three : (∃! χ : DirichletCharacter ℂ 3, χ ≠ 1) ∧
    0 < Real.log (Real.log 9) := by
  constructor
  · apply (Nat.card_eq_two_iff' (1 : DirichletCharacter ℂ 3)).mp
    rw [card_eq_totient_of_hasEnoughRootsOfUnity, Nat.totient_prime Nat.prime_three]
  · have h := Real.log_pos (log_lower (q := 3) (by decide))
    norm_num at h
    exact h

open scoped ComplexOrder
open ArithmeticFunction

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

theorem quadratic_of_real (h : ∀ a, (χ a).im = 0) : χ.IsQuadratic := by
  intro a
  by_cases hu : IsUnit a
  · have he : χ a = ((χ a).re : ℂ) := by
      apply Complex.ext
      · rfl
      · exact h a
    have hn : ‖χ a‖ = 1 := χ.unit_norm_eq_one hu.unit
    rw [he, norm_real, Real.norm_eq_abs] at hn
    right
    rw [he]
    rcases eq_or_eq_neg_of_abs_eq hn with h' | h' <;> simp [h']
  · exact Or.inl (χ.map_nonunit hu)

/-- The coefficients of ζ(s)L(s,χ) are nonnegative when χ is real. -/
theorem nonnegative_right (h : ∀ a, (χ a).im = 0) {x : ℝ} (hx : 1 < x) :
    0 ≤ χ.LFunction x := by
  have hs : 1 < (x : ℂ).re := hx
  have hpos : 0 ≤ LSeries χ.zetaMul x := by
    have hq := MulChar.isQuadratic_iff_sq_eq_one.mp (quadratic_of_real χ h)
    exact tsum_nonneg fun n => LSeries.term_nonneg (zetaMul_nonneg hq n) x
  have he : riemannZeta x * χ.LFunction x = LSeries χ.zetaMul x := by
    rw [zetaMul, ← coe_mul, LSeries_convolution', χ.LFunction_eq_LSeries hs]
    · congr 1
      · simp_rw [← LSeries_zeta_eq_riemannZeta hs, ← natCoe_apply]
      · exact LSeries_congr χ.apply_eq_toArithmeticFunction_apply _
    · exact LSeriesSummable_zeta_iff.mpr hs
    · exact (LSeriesSummable_congr _ fun hn =>
        (χ.apply_eq_toArithmeticFunction_apply hn).symm).mpr (χ.LSeriesSummable_of_one_lt_re hs)
  rw [← he, Complex.nonneg_iff, mul_re, mul_im, riemannZeta_im_eq_zero_of_one_lt hx,
    zero_mul, sub_zero, zero_mul, add_zero] at hpos
  have hz := riemannZeta_re_pos_of_one_lt hx
  exact Complex.nonneg_iff.mpr ⟨nonneg_of_mul_nonneg_right hpos.1 hz,
    ((mul_eq_zero.mp hpos.2.symm).resolve_left hz.ne').symm⟩

theorem real_value (hχ : χ ≠ 1) (h : ∀ a, (χ a).im = 0) :
    χ.LFunction 1 = (‖χ.LFunction 1‖ : ℂ) := by
  have hlim : Tendsto (fun x : ℝ => χ.LFunction x) (𝓝[>] 1) (𝓝 (χ.LFunction 1)) := by
    have ht := (differentiable_LFunction hχ).continuous.comp Complex.continuous_ofReal
    simpa only [Function.comp_def, ofReal_one] using
      ((ht.continuousAt (x := (1:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (1:ℝ))))
  exact Complex.eq_coe_norm_of_nonneg (ge_of_tendsto hlim
    (eventually_mem_nhdsWithin.mono fun _ hx => nonnegative_right χ h hx))

end AtOne

/-- For a real nonprincipal character, the lower bound holds for the real
value itself. -/
theorem littlewood_L_one_real (hg : PrimitiveGRH) :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, 2 ≤ q → ∀ [NeZero q] (χ : DirichletCharacter ℂ q),
      χ ≠ 1 → (∀ a, (χ a).im = 0) →
        (χ.LFunction 1).im = 0 ∧ c / Real.log (Real.log (3 * (q : ℝ))) ≤ (χ.LFunction 1).re := by
  obtain ⟨c,_,hc,_,h⟩ := littlewood_L_one hg
  refine ⟨c,hc,?_⟩
  intro q hq _ χ hχ hr
  rw [AtOne.real_value χ hχ hr]
  exact ⟨rfl,(h q hq χ hχ).1⟩

end
end GRHPillars
