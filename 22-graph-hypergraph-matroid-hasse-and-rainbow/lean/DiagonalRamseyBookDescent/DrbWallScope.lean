import Mathlib
import DiagonalRamseyBookDescent.DrbWallBound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DiagonalRamseyBookDescent

theorem wallCubicUpper {r v : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hv : v ≤ 0) :
    wallCubicValue r v ≤ 2 := by
  have h₁ := Real.log_le_sub_one_of_pos (show 0 < 1+r by linarith)
  have h₂ := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
  rw [Real.log_inv] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₂ hr.le
  rw [mul_sub, mul_inv_cancel₀ hr.ne'] at h₃
  have h₄ := mul_nonpos_of_nonneg_of_nonpos (mul_pos hr (Real.exp_pos (-r))).le hv
  have h₅ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1+r by linarith)
  have h₆ := mul_le_mul_of_nonneg_right hr1 hr.le
  unfold wallCubicValue
  linarith only [h₃, h₄, h₅, h₆, hr1]

theorem wallSparseSource (t : ℝ) : wallSampled (fun _ => 0) t ≤ 2 := by
  unfold wallSampled
  repeat' first | split | (apply wallCubicUpper <;> norm_num <;> linarith) | norm_num

theorem wallSparseLeaf (u : WallProfile) :
    wallFeasible (wallSampled (fun _ => 0)) u (1/2) 1 4 := by
  refine ⟨by norm_num, by norm_num, 1, 1/2, 3, 3, Or.inl ⟨?_, ?_⟩⟩
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, ?_, 1, by norm_num, ?_⟩
    · rw [show (1:ℝ) - 1/2 = 2⁻¹ by norm_num, one_div, Real.log_inv, div_inv_eq_mul]
      linarith [Real.log_two_lt_d9]
    · intro t ht
      linarith [wallSparseSource t]
  · rw [one_div, Real.log_inv]
    linarith [Real.log_two_lt_d9]

theorem wallFiniteSandwich :
    let b := (wallOperator (wallSampled (fun _ => 0))).gfp (1/2) 1
    ENNReal.ofReal (243/200) ≤ b ∧ b ≤ ENNReal.ofReal 4 := by
  refine ⟨wallSampleFixed _, ?_⟩
  let f := wallSampled (fun _ => 0)
  change (wallOperator f).gfp (1/2) 1 ≤ ENNReal.ofReal 4
  rw [← (wallOperator f).map_gfp]
  change sInf (wallCosts _ _ _ _) ≤ _
  exact sInf_le ⟨4, wallSparseLeaf _, rfl⟩

theorem wallInfimumFeasible (f : ℝ → ℝ) (p s : ℝ) :
    (wallOperator f).gfp p s =
      sInf {c | ∃ n, c ∈ wallCosts f (wallDepth f n) p s} := by
  rw [← wallGreatestFixedPoint]
  apply le_antisymm
  · apply le_sInf
    rintro c ⟨n, hc⟩
    exact (iInf_le (fun i => wallDepth f i p s) (n+1)).trans (sInf_le hc)
  · apply le_iInf
    intro n
    cases n with
    | zero => exact le_top
    | succ n =>
      change _ ≤ sInf (wallCosts f (wallDepth f n) p s)
      exact sInf_le_sInf fun c hc => ⟨n, hc⟩

theorem wallClippedDensity {f : ℝ → ℝ} {p q : ℝ} (hpq : p ≤ q) (hq : q < 1)
    (s : ℝ) : (wallOperator f).gfp q s ≤ (wallOperator f).gfp p s := by
  rw [← (wallOperator f).map_gfp]
  change sInf (wallCosts _ _ _ _) ≤ sInf (wallCosts _ _ _ _)
  apply sInf_le_sInf
  rintro _ ⟨z, ⟨hs, hz, w, μ, A, B, hc⟩, rfl⟩
  refine ⟨z, ⟨hs, hz, w, μ, A, B, ?_⟩, rfl⟩
  rcases hc with ⟨⟨hp, _, hw, hμ, hm, hA, hB, hctrl, hsrc⟩, h⟩ |
      ⟨π, θ, a, b, hπ, _, had, r, hb, h⟩
  · have hl := div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log hp hpq))
      (sub_nonneg.mpr hm.le)
    exact Or.inl ⟨⟨hp.trans_le hpq, hq, hw, hμ, hm, hA, hB,
      (add_le_add_right hl _).trans_lt hctrl, hsrc⟩, h⟩
  · exact Or.inr ⟨π, θ, a, b, hπ.trans_le hpq, hq, had, r, hb, h⟩

theorem wallStrictLeaf {f : ℝ → ℝ} {p w μ A B s z : ℝ}
    (ha : wallAdmissible f p w μ A B) (hs : 0 < s) (hz : 0 < z)
    (hc : A + s * B + w * s * (-Real.log μ) ≤ (1+w) * z) :
    (wallOperator f).gfp p s ≤ ENNReal.ofReal z := by
  rw [← (wallOperator f).map_gfp]
  by_contra! hlt
  have hopen := ENNReal.continuous_ofReal.continuousAt.eventually (gt_mem_nhds hlt)
  obtain ⟨y, hy, hyb⟩ := ((Filter.Eventually.filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi z)) hopen).and
    (Filter.eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  have hyz : z < y := hyb
  have hw := ha.2.2.1
  have h₁ := mul_lt_mul_of_pos_left hyz (show 0 < 1+w by linarith)
  have hyf : wallFeasible f (wallOperator f).gfp p s y :=
    ⟨hs, hz.trans hyz, w, μ, A, B, Or.inl ⟨ha, hc.trans_lt h₁⟩⟩
  exact (not_lt_of_ge (show wallOperator f (wallOperator f).gfp p s ≤ ENNReal.ofReal y from
    sInf_le (s := wallCosts f (wallOperator f).gfp p s) ⟨y, hyf, rfl⟩)) hy

end DiagonalRamseyBookDescent

#print axioms DiagonalRamseyBookDescent.wallCubicUpper
#print axioms DiagonalRamseyBookDescent.wallSparseSource
#print axioms DiagonalRamseyBookDescent.wallSparseLeaf
#print axioms DiagonalRamseyBookDescent.wallFiniteSandwich
#print axioms DiagonalRamseyBookDescent.wallInfimumFeasible
#print axioms DiagonalRamseyBookDescent.wallClippedDensity
#print axioms DiagonalRamseyBookDescent.wallStrictLeaf
