module

public import GRHPillars.OscLocalDisk

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApplications
noncomputable section

open GRHPillars GRHPillars.Contour Complex DirichletCharacter Filter Metric Set
open scoped Topology Classical

namespace ZeroCount

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Off the pole the regularization preserves both zeros and their orders. -/
theorem regularization {z : ℂ} (hz : z ≠ 1) :
    (regularizedL χ z = 0 ↔ χ.LFunction z = 0) ∧
    analyticOrderAt (regularizedL χ) z = analyticOrderAt χ.LFunction z := by
  by_cases hχ : χ = 1
  · subst χ
    let L := LFunction (1 : DirichletCharacter ℂ q)
    have he : regularizedL (1 : DirichletCharacter ℂ q) =ᶠ[𝓝 z] fun w => (w - 1) * L w := by
      filter_upwards [eventually_ne_nhds hz] with w hw
      simp only [regularizedL, eq_self, ite_true, LFunctionTrivChar₁, Function.update_of_ne hw]
      rfl
    have hL : DifferentiableOn ℂ L {w | w ≠ 1} := fun w hw =>
      (differentiableAt_LFunction _ w (.inl hw)).differentiableWithinAt
    have hA : AnalyticAt ℂ L z := hL.analyticAt (isOpen_ne.mem_nhds hz)
    have hB : AnalyticAt ℂ (fun w : ℂ => w - 1) z := analyticAt_id.sub analyticAt_const
    constructor
    · rw [he.eq_of_nhds, mul_eq_zero, or_iff_right (sub_ne_zero.mpr hz)]
    · rw [analyticOrderAt_congr he, analyticOrderAt_fun_mul hB hA,
        hB.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hz), zero_add]
  · simp [regularizedL, hχ]

/-- No infinite-order zero is converted to zero by taking the natural order. -/
theorem order_finite {z : ℂ} (hz : z ≠ 1) : analyticOrderAt χ.LFunction z ≠ ⊤ := by
  rw [← (regularization χ hz).2]
  let c : ℂ := ⟨2,0⟩
  have hn : regularizedL χ c ≠ 0 :=
    norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1/4).trans_le (norm_regularizedL_anchor χ 0))
  have ha := analytic_regularizedL χ
  exact ha.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ c)
    (mem_univ z) (by simp [(ha c (mem_univ _)).analyticOrderAt_eq_zero.mpr hn])

theorem order_pos {z : ℂ} (hz : z ≠ 1) (hzero : χ.LFunction z = 0) :
    0 < analyticOrderNatAt χ.LFunction z := by
  have ha := analytic_regularizedL χ z (mem_univ _)
  have hn := ha.analyticOrderAt_ne_zero.mpr ((regularization χ hz).1.mpr hzero)
  rw [(regularization χ hz).2, ← Nat.cast_analyticOrderNatAt (order_finite χ hz)] at hn
  exact Nat.pos_of_ne_zero fun h => hn (by rw [h, Nat.cast_zero])

/- Disk growth and anchor estimates adapted from GRHPillars.OscLocalDisk (Apache-2.0).
Keep the exact set equality and the order from DiskLog.logDeriv_local_disk. -/
theorem counted_disk (t : ℝ) :
    ∃ Z : Finset ℂ,
      (↑Z = {ρ ∈ closedBall (⟨2,t⟩ : ℂ) (22/25 * (15/8)) | regularizedL χ ρ = 0}) ∧
      ∑ ρ ∈ Z, (analyticOrderNatAt (regularizedL χ) ρ : ℝ) ≤
        Osc.countConstant * logHeight q t := by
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
  obtain ⟨Z, hZ, hMass, _⟩ := DiskLog.logDeriv_local_disk hR hf hf0 hB2 hfB
  refine ⟨Z, hZ, hMass.trans ?_⟩
  have hpos := Real.log_pos (show (1:ℝ) < 12/11 by norm_num)
  refine (div_le_div_of_nonneg_right hScaleLog hpos.le).trans_eq ?_
  change 13 * L / _ = Osc.countConstant * L
  unfold Osc.countConstant
  ring

theorem countConstant_pos : 0 < Osc.countConstant :=
  div_pos (by norm_num) (Real.log_pos (by norm_num))

theorem window_in_disk {t : ℝ} {z : ℂ} (hz : z.re = 1/2)
    (hu : z.im ∈ Icc t (t + 1)) :
    z ∈ closedBall (⟨2,t + 1/2⟩ : ℂ) (22/25 * (15/8)) := by
  rw [mem_closedBall_iff_norm, ← sq_le_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm,
    normSq_apply, sub_re, sub_im, hz]
  obtain ⟨h₁,h₂⟩ := hu
  dsimp only
  linarith only [mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr h₁)]

theorem window_log (q : ℕ) [NeZero q] (t : ℝ) :
    logHeight q (t + 1/2) ≤ Real.log (3 * (q : ℝ) * (2 + |t|)) := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast q.pos_of_neZero
  unfold logHeight
  apply Real.log_le_log (by positivity)
  have h := abs_add_le t (1/2)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1/2)] at h
  have hb : 2 * (2 + |t + 1/2|) ≤ 3 * (2 + |t|) := by linarith [abs_nonneg t]
  linarith only [mul_le_mul_of_nonneg_left hb hq.le]

end ZeroCount

open ZeroCount

/-- The count uses the entire closed height window and exact multiplicity
for Mathlib's Dirichlet L-function, even for an imprimitive character. -/
theorem unit_zero_count (hg : PrimitiveGRH) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) :
    ∃ Z : Finset ℂ, (∀ ρ : ℂ, ρ ∈ Z ↔
      0 < ρ.re ∧ ρ.re < 1 ∧ ρ.im ∈ Icc t (t+1) ∧ χ.LFunction ρ = 0) ∧
      ∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℝ) ≤
        Osc.countConstant * Real.log (3 * (q : ℝ) * (2 + |t|)) := by
  obtain ⟨D, hD, hmass⟩ := counted_disk χ (t + 1/2)
  let P (ρ : ℂ) := 0 < ρ.re ∧ ρ.re < 1 ∧ ρ.im ∈ Icc t (t+1) ∧ χ.LFunction ρ = 0
  refine ⟨D.filter P, ?_, ?_⟩
  · intro ρ
    rw [Finset.mem_filter]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    obtain ⟨h₁,h₂,hu,hz⟩ := h
    have hne : ρ ≠ 1 := by rintro rfl; simp at h₂
    have hline := all_of_primitive hg q χ ρ h₁ h₂ hz
    rw [← Finset.mem_coe, hD]
    exact ⟨window_in_disk hline hu, (regularization χ hne).1.mpr hz⟩
  calc
    _ = ∑ ρ ∈ D.filter P, (analyticOrderNatAt (regularizedL χ) ρ : ℝ) := by
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      have h : ρ.re < 1 := (Finset.mem_filter.mp hρ).2.2.1
      have hne : ρ ≠ 1 := by rintro rfl; simp at h
      rw [analyticOrderNatAt, analyticOrderNatAt, (regularization χ hne).2]
    _ ≤ ∑ ρ ∈ D, (analyticOrderNatAt (regularizedL χ) ρ : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; positivity)
    _ ≤ _ := hmass.trans (mul_le_mul_of_nonneg_left (window_log q t) countConstant_pos.le)

/-- The windows have closed endpoints. Assigning each zero to the window
indexed by ⌊Im ρ + T⌋ counts shared endpoints once, including the top boundary. -/
theorem global_zero_count (hg : PrimitiveGRH) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (T : ℝ) (hT : 1 ≤ T) :
    ∃ Z : Finset ℂ, (∀ ρ : ℂ, ρ ∈ Z ↔
      0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T ∧ χ.LFunction ρ = 0) ∧
      ∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℝ) ≤
        3 * Osc.countConstant * T * Real.log (3 * (q : ℝ) * (2 + T)) := by
  let I := Finset.range (⌊2*T⌋₊ + 1)
  let u (k : ℕ) := (k : ℝ) - T
  let j (ρ : ℂ) := ⌊ρ.im + T⌋₊
  let P (ρ : ℂ) := 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T ∧ χ.LFunction ρ = 0
  let m (ρ : ℂ) := (analyticOrderNatAt χ.LFunction ρ : ℝ)
  let B := Osc.countConstant * Real.log (3 * (q : ℝ) * (2 + T))
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.succ_le_of_lt q.pos_of_neZero
  have hB : 0 ≤ B := mul_nonneg countConstant_pos.le (Real.log_nonneg (by nlinarith only [hq,hT]))
  choose W hW hw using fun k => unit_zero_count hg q χ (u k)
  have hmap (ρ : ℂ) (hρ : P ρ) : j ρ ∈ I ∧ ρ ∈ W (j ρ) := by
    obtain ⟨ha,hb,hc,hd⟩ := hρ
    obtain ⟨hc₁,hc₂⟩ := abs_le.mp hc
    have hu : (j ρ : ℝ) ≤ ρ.im + T := Nat.floor_le (by linarith)
    have hl : ρ.im + T < (j ρ : ℝ) + 1 := Nat.lt_floor_add_one _
    refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (by linarith))),
      (hW _ ρ).mpr ⟨ha,hb,?_,hd⟩⟩
    rw [mem_Icc]
    unfold u
    constructor <;> linarith
  let Z := (I.biUnion W).filter P
  have hZ (ρ : ℂ) : ρ ∈ Z ↔ P ρ := by
    unfold Z; rw [Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨Finset.mem_biUnion.mpr
      ⟨j ρ, (hmap ρ h).1, (hmap ρ h).2⟩, h⟩⟩
  have hcover : ∀ ρ ∈ Z, j ρ ∈ I := fun ρ hρ => (hmap ρ ((hZ ρ).mp hρ)).1
  have hw' (k : ℕ) (hk : k ∈ I) : (∑ ρ ∈ Z with j ρ = k, m ρ) ≤ B := by
    have hs : (Z.filter fun ρ => j ρ = k) ⊆ W k := by
      intro ρ hρ
      obtain ⟨hmem, rfl⟩ := Finset.mem_filter.mp hρ
      exact (hmap ρ ((hZ ρ).mp hmem)).2
    have hkr : (k : ℝ) ≤ 2*T :=
      (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).trans
        (Nat.floor_le (by linarith))
    have hu : |u k| ≤ T := by rw [abs_le]; unfold u; constructor <;> linarith
    refine (Finset.sum_le_sum_of_subset_of_nonneg hs (f := m)
      (by intros; unfold m; positivity)).trans ((hw k).trans ?_)
    apply mul_le_mul_of_nonneg_left _ countConstant_pos.le
    apply Real.log_le_log (by positivity)
    gcongr
  refine ⟨Z, hZ, ?_⟩
  have hcard : (I.card : ℝ) ≤ 3*T := by
    unfold I
    rw [Finset.card_range, Nat.cast_add, Nat.cast_one]
    linarith only [Nat.floor_le (show 0 ≤ 2*T by linarith), hT]
  calc
    _ = ∑ k ∈ I, ∑ ρ ∈ Z with j ρ = k, m ρ := (Finset.sum_fiberwise_of_maps_to hcover m).symm
    _ ≤ I.card • B := Finset.sum_le_card_nsmul _ _ B hw'
    _ ≤ 3*T * B := by rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard hB
    _ = _ := by unfold B; ring

theorem proved_unit_zero_count (hg : PrimitiveGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ),
      ∃ Z : Finset ℂ, (∀ ρ : ℂ, ρ ∈ Z ↔
        0 < ρ.re ∧ ρ.re < 1 ∧ ρ.im ∈ Icc t (t+1) ∧ χ.LFunction ρ = 0) ∧
        ∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℝ) ≤
          C * Real.log (3 * (q : ℝ) * (2 + |t|)) :=
  ⟨Osc.countConstant, countConstant_pos, unit_zero_count hg⟩

theorem proved_global_zero_count (hg : PrimitiveGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ), 1 ≤ T →
      ∃ Z : Finset ℂ, (∀ ρ : ℂ, ρ ∈ Z ↔
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T ∧ χ.LFunction ρ = 0) ∧
        ∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℝ) ≤
          C * T * Real.log (3 * (q : ℝ) * (2 + T)) :=
  ⟨3 * Osc.countConstant, mul_pos (by norm_num) countConstant_pos, global_zero_count hg⟩

end
end GRHApplications
