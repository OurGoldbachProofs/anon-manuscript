module

public import GRHPillars.Reciprocal

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars
noncomputable section
open Complex Contour Zeta Metric Set
open scoped Classical

namespace Growth

/-- The inner radius is fixed once ε is given, whereas the power tracks Q. -/
theorem crossing {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, 1 ≤ r ∧ r < 3/2 ∧ ∀ Q : ℝ, 2 ≤ Q → ∃ n : ℕ,
      ((3/2)/r)^n ≤ Real.exp 1 * Q^(ε/2) ∧ Q^2 * ((3/2)/(7/4))^n ≤ 1 := by
  let η := min (ε/32) (1/8)
  have hη : 0 < η := by unfold η; positivity
  have hη' : η ≤ 1/8 := min_le_right _ _
  have ha : η ≤ ε/32 := min_le_left _ _
  have hb : 1/8 ≤ Real.log (7/6) := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 7/6)]
  have hc : Real.exp η ≤ 7/6 :=
    (Real.log_le_log_iff (by positivity) (by norm_num)).mp (by rw [Real.log_exp]; exact hη'.trans hb)
  let r := (3/2) / Real.exp η
  have hr : 1 ≤ r := (one_le_div (Real.exp_pos η)).mpr (by linarith)
  have hr' : r < 3/2 := div_lt_self (by norm_num) (Real.one_lt_exp_iff.mpr hη)
  refine ⟨r,hr,hr',?_⟩
  intro Q hQ
  have hQ' : 0 < Q := by linarith
  have hL := Real.log_pos (by linarith : 1 < Q)
  let n := ⌈16 * Real.log Q⌉₊
  have hn : 16 * Real.log Q ≤ n := Nat.le_ceil _
  have hn' : (n:ℝ) < 16 * Real.log Q + 1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨n,?_,?_⟩
  · rw [show (3/2)/r = Real.exp η by unfold r; field_simp]
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_exp, Real.log_exp, Real.log_rpow hQ']
    linarith only [mul_le_mul_of_nonneg_right hn'.le hη.le,
      mul_le_mul_of_nonneg_right ha hL.le, hη']
  · rw [show ((3/2)/(7/4):ℝ) = 1 / (7/6) by norm_num, div_pow, one_pow,
      ← mul_div_assoc, mul_one, div_le_one (by positivity)]
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow, Real.log_pow]
    push_cast
    linarith only [hn,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg n)]

/-- Apply the maximum modulus principle to the function itself. Possible
zeros on the boundary of the critical disk introduce no singularity. -/
theorem critical_disk (hg : PrimitiveGRH) {ε : ℝ} (he : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (t : ℝ) (z : ℂ), ‖z‖ ≤ 3/2 →
      ‖regularizedL χ (anchor t+z)‖ ≤ A * ((q:ℝ)*(2+|t|))^ε * ‖regularizedL χ (anchor t)‖ := by
  obtain ⟨r,hr,hr',h⟩ := crossing he
  obtain ⟨C,hC,hc⟩ := disk_comparison hg hr hr' (half_pos he)
  refine ⟨C * Real.exp 1 + 900, by positivity, ?_⟩
  intro q _ χ t z hz
  let Q := (q:ℝ)*(2+|t|)
  let v := ‖regularizedL χ (anchor t)‖
  have hQ : 2 ≤ Q := scale_ge_two q t
  have hp : 0 < Q := by linarith
  have hv : 0 ≤ v := norm_nonneg _
  obtain ⟨n,hi,ho⟩ := h Q hQ
  let J := fun w => regularizedL χ (anchor t + w)
  have hd : DifferentiableOn ℂ J (closedBall 0 (7/4)) := by
    intro w _
    exact ((analytic_regularizedL χ (anchor t + w) (mem_univ _)).comp
      (analyticAt_const.add analyticAt_id)).differentiableAt.differentiableWithinAt
  have h₁ (w : ℂ) (hw : ‖w‖ ≤ r) : ‖J w‖ ≤ C * Q^(ε/2) * v := (hc q χ t w hw).1
  have h₂ (w : ℂ) (hw : ‖w‖ ≤ 7/4) : ‖J w‖ ≤ 900 * Q^2 * v := outer_growth χ t w hw
  refine (annulus (by linarith : 0 < r) hr'.le (by norm_num)
    (by positivity) (by positivity) hd h₁ h₂ n hz).trans ?_
  have hε : 1 ≤ Q^ε := Real.one_le_rpow (by linarith) he.le
  have hpow : Q^(ε/2) * Q^(ε/2) = Q^ε := by rw [← Real.rpow_add hp, add_halves]
  calc
    _ = C * Q^(ε/2) * v * ((3/2)/r)^n + 900 * v * (Q^2 * ((3/2)/(7/4))^n) := by ring
    _ ≤ C * Q^(ε/2) * v * (Real.exp 1 * Q^(ε/2)) + 900 * v * Q^ε :=
      add_le_add (mul_le_mul_of_nonneg_left hi (by positivity))
        (mul_le_mul_of_nonneg_left (ho.trans hε) (by positivity))
    _ = C * Real.exp 1 * (Q^(ε/2) * Q^(ε/2)) * v + 900 * v * Q^ε := by ring
    _ = (C * Real.exp 1 + 900) * Q^ε * v := by rw [hpow]; ring

end Growth

/-- Generalized Lindelöf, uniform up to and including the critical line.
Only the principal character requires the exclusion around the pole. -/
theorem LFunction_lindelof (hg : PrimitiveGRH) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      1/2 ≤ s.re → (χ ≠ 1 ∨ 1/4 ≤ ‖s - 1‖) →
      ‖χ.LFunction s‖ ≤ C * ((q:ℝ) * (2 + |s.im|))^ε := by
  obtain ⟨A,hA,h⟩ := Growth.critical_disk hg he
  obtain ⟨B,hB,hb⟩ := Growth.right_bound
  refine ⟨max (7 * A * B) B, lt_max_of_lt_right hB, ?_⟩
  intro q _ χ s hs hn
  let Q := (q:ℝ) * (2 + |s.im|)
  have hQ : 2 ≤ Q := Growth.scale_ge_two q s.im
  have hp : 1 ≤ Q^ε := Real.one_le_rpow (by linarith) he.le
  have hpos : 0 ≤ Q^ε := zero_le_one.trans hp
  rcases le_total s.re 2 with h'|h'
  · let a := anchor s.im
    have hz : ‖s - a‖ ≤ 3/2 := by rw [Growth.anchor_dist h']; linarith
    have hne : a ≠ 1 := by intro e; have := congrArg re e; norm_num [a, anchor] at this
    have hs' : χ ≠ 1 ∨ s ≠ 1 := hn.imp_right fun h₁ e => by norm_num [e] at h₁
    have hf : 0 < ‖poleFactor χ s‖ ∧ ‖poleFactor χ a‖ ≤ 7 * ‖poleFactor χ s‖ := by
      by_cases hχ : χ = 1
      · have h₁ := hn.resolve_left (not_not.mpr hχ)
        have h₂ : ‖a - 1‖ ≤ ‖s - a‖ + ‖s - 1‖ := by
          rw [norm_sub_rev s a]
          exact norm_sub_le_norm_sub_add_norm_sub a s 1
        simp only [poleFactor, hχ, ite_true]
        constructor <;> linarith
      · simp [poleFactor,hχ]
    have hu := h q χ s.im _ hz
    change ‖regularizedL χ (a + (s - a))‖ ≤ A * Q^ε * ‖regularizedL χ a‖ at hu
    rw [add_sub_cancel, regularized_eq χ hs', regularized_eq χ (.inr hne),
      norm_mul, norm_mul] at hu
    apply le_of_mul_le_mul_left _ hf.1
    refine hu.trans ?_
    calc
      _ ≤ A * Q^ε * (7 * ‖poleFactor χ s‖ * B) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hf.2 (hb q χ a (by norm_num [a,anchor]))
          (norm_nonneg _) (by positivity)) (by positivity)
      _ = ‖poleFactor χ s‖ * (7 * A * B * Q^ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos) (norm_nonneg _)
  · exact (hb q χ s (by linarith)).trans ((le_max_right _ _).trans
      (le_mul_of_one_le_right (le_trans hB.le (le_max_right _ _)) hp))

end
end GRHPillars
