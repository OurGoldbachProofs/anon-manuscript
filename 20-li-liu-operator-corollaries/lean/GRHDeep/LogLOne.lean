module

/- The passage from finite sums to the open half-plane follows
   GRHPillars.TwistTail (Apache-2.0). At the boundary the logarithm
   is specified by its ordered limit, without a branch assumption. -/
public import GRHDeep.LogLBlocks

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeep
noncomputable section
open GRHPillars Finset Filter ArithmeticFunction
open scoped Topology Classical

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The prime part alone, with the principal main term retained.
There is no restriction on the size of the modulus relative to x. -/
theorem theta_character (hg : PrimitiveGRH) (x : ℝ) (hx : 4 ≤ x) :
    ‖(∑ p ∈ Nat.primesLE ⌊x⌋₊, χ p * (Real.log p : ℂ)) -
      (if χ = 1 then (1:ℂ) else 0) * x‖ ≤
      (10^17 + 2) * Real.sqrt x * Real.log (3 * (q:ℝ) * x)^2 := by
  have hx0 : 0 < x := by linarith
  have hq : (1:ℝ) ≤ q := by exact_mod_cast Nat.pos_of_neZero q
  have h1 : x ≤ 3 * (q:ℝ) * x := le_mul_of_one_le_left hx0.le (by linarith)
  have hl : Real.log x ≤ Real.log (3 * (q:ℝ) * x)^2 :=
    (Real.log_le_log hx0 h1).trans (le_self_pow₀ (one_le_log (hx.trans h1)) (by decide))
  let f (n : ℕ) := χ n * (vonMangoldt n : ℂ)
  have he : (∑ p ∈ Nat.primesLE ⌊x⌋₊, χ p * (Real.log p : ℂ)) =
      (∑ n ∈ Icc 1 ⌊x⌋₊, f n) - ∑ n ∈ Ioc 0 ⌊x⌋₊ with ¬n.Prime, f n := by
    rw [show Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ from Icc_succ_left_eq_Ioc 0 _,
      ← sum_filter_add_sum_filter_not _ Nat.Prime f, add_sub_cancel_right]
    refine sum_congr ?_ (fun p hp => by unfold f; rw [vonMangoldt_apply_prime (mem_filter.mp hp).2])
    ext p
    rw [Nat.mem_primesLE, mem_filter, mem_Ioc]
    exact ⟨fun h => ⟨⟨h.2.pos,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
  have hp : ‖∑ n ∈ Ioc 0 ⌊x⌋₊ with ¬n.Prime, f n‖ ≤ 2 * Real.sqrt x * Real.log x := by
    refine (norm_sum_le _ _).trans (le_trans ?_ (Chebyshev.psi_sub_theta_le (by linarith)))
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
    refine sum_le_sum fun n _ => ?_
    unfold f
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
    exact mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)
  rw [he, sub_right_comm]
  refine (norm_sub_le _ _).trans ((add_le_add (psi_character hg x hx q χ) hp).trans ?_)
  rw [add_mul, add_mul]
  gcongr
  exact psiConstant_le

theorem nonprincipal_prime_log_sum (hg : PrimitiveGRH) (hχ : χ ≠ 1) (x : ℝ) (hx : 4 ≤ x) :
    ‖∑ p ∈ Nat.primesLE ⌊x⌋₊, χ p * (Real.log p : ℂ)‖ ≤
      (10^17 + 2) * Real.sqrt x * Real.log (3 * (q:ℝ) * x)^2 := by
  simpa only [ite_eq_right hχ, zero_mul, sub_zero] using theta_character χ hg x hx

namespace LogL

theorem budget_limit (q : ℕ) [NeZero q] : Tendsto (budget q) atTop (𝓝 0) := by
  have h := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (8 * 10^19)
  rw [mul_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_ge_atTop 4] with n hn
    have hl := one_le_log (show (4:ℝ) ≤ n by exact_mod_cast hn)
    unfold budget
    positivity
  filter_upwards [eventually_ge_atTop 4, eventually_ge_atTop (3*q)] with n hn hq
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hq' : (3:ℝ) * q ≤ n := by exact_mod_cast hq
  have hx := one_le_log hn'
  have ht : (1:ℝ) ≤ q := by exact_mod_cast Nat.pos_of_neZero q
  have hpos : 0 ≤ Real.log (3 * (q:ℝ) * n) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
  have hl : Real.log (3 * (q:ℝ) * n) ≤ 2 * Real.log n := by
    rw [Real.log_mul (by positivity) (by positivity), two_mul]
    exact add_le_add (Real.log_le_log (by positivity) hq') le_rfl
  change budget q n ≤ 8 * 10^19 * (Real.log n / (n:ℝ)^(1/2:ℝ))
  unfold budget
  rw [← Real.sqrt_eq_rpow]
  calc
    _ ≤ 2 * 10^19 * (2 * Real.log n)^2 / (Real.sqrt n * Real.log n) := by gcongr
    _ = _ := by field_simp; ring

theorem ordered_limit (hg : PrimitiveGRH) (hχ : χ ≠ 1) :
    ∃ z : ℂ, Tendsto (weighted χ 1) atTop (𝓝 z) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨N,hN,he⟩ := ((eventually_ge_atTop 64).and ((budget_limit q).eventually
    (gt_mem_nhds hε))).exists
  refine ⟨N,fun K hk => ?_⟩
  rw [dist_eq_norm]
  exact (finite_tail χ hg hχ le_rfl hN hk).trans_lt he

omit [NeZero q] in
theorem weighted_continuous (K : ℕ) : ContinuousAt (fun s => weighted χ s K) 1 := by
  unfold weighted
  apply tendsto_finsetSum
  intro n hn
  have hp : 0 < (n : ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
  have hc : ContinuousAt (fun s : ℝ => weight s n) 1 :=
    (continuousAt_const.rpow continuousAt_id.neg (.inl hp.ne')).div_const _
  exact (Complex.continuous_ofReal.continuousAt.comp hc).tendsto.const_mul _

def coeff {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  χ n * (vonMangoldt n : ℂ) / Real.log n

omit [NeZero q] in
theorem coeff_le (n : ℕ) (hn : n ≠ 0) : ‖coeff χ n‖ ≤ 1 := by
  rcases eq_or_ne n 1 with rfl | h
  · simp [coeff]
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  rw [coeff, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg, abs_of_pos hl,
    div_le_iff₀ hl, one_mul]
  exact (mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)).trans vonMangoldt_le_log

omit [NeZero q] in
theorem weighted_limit {s : ℝ} (hs : 1 < s) :
    Tendsto (weighted χ s) atTop (𝓝 (LSeries (coeff χ) s)) := by
  have hr : 1 < (s : ℂ).re := hs
  have hS : Summable (LSeries.term (coeff χ) s) :=
    LSeriesSummable_of_bounded_of_one_lt_re (coeff_le χ) hr
  apply ((tendsto_add_atTop_iff_nat 1).mpr hS.hasSum.tendsto_sum_nat).congr'
  filter_upwards with K
  rw [Nat.range_succ_eq_Icc_zero, ← insert_Icc_add_one_left_eq_Icc (Nat.zero_le K),
    sum_insert (by simp), LSeries.term_zero, zero_add, zero_add]
  refine sum_congr rfl fun n _ => ?_
  rw [LSeries.term_def₀ (show coeff χ 0 = 0 by simp [coeff]), weight,
    Complex.ofReal_div, Complex.ofReal_cpow (by positivity), Complex.ofReal_natCast,
    Complex.ofReal_neg, coeff]
  ring

/-- The same majorant controls the complete tail in the open half-plane
and at the limiting real argument. -/
theorem tail (hg : PrimitiveGRH) (hχ : χ ≠ 1) {s : ℝ} (hs : 1 ≤ s)
    {z : ℂ} (hz : Tendsto (weighted χ s) atTop (𝓝 z)) {N : ℕ} (hN : 64 ≤ N) :
    ‖z - weighted χ s N‖ ≤ budget q N := by
  apply le_of_tendsto (hz.sub_const (weighted χ s N)).norm
  filter_upwards [eventually_ge_atTop N] with K hK
  exact finite_tail χ hg hχ hs hN hK

theorem boundary_value (hg : PrimitiveGRH) (hχ : χ ≠ 1)
    {z : ℂ} (hz : Tendsto (weighted χ 1) atTop (𝓝 z)) :
    Tendsto (fun s : ℝ => LSeries (coeff χ) s) (𝓝[>] 1) (𝓝 z) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h3 : 0 < ε/3 := by positivity
  obtain ⟨N,hN,he⟩ := ((eventually_ge_atTop 64).and ((budget_limit q).eventually
    (gt_mem_nhds h3))).exists
  have hc := (weighted_continuous χ N).continuousWithinAt (s := Set.Ioi 1)
  filter_upwards [eventually_mem_nhdsWithin, Metric.tendsto_nhds.mp hc.tendsto _ h3] with s hs h
  apply lt_of_le_of_lt (dist_triangle4 _ (weighted χ s N) (weighted χ 1 N) _)
  have ht := tail χ hg hχ (le_of_lt hs) (weighted_limit χ hs) hN
  have hu := tail χ hg hχ le_rfl hz hN
  rw [← dist_eq_norm] at ht hu
  rw [dist_comm _ z]
  linarith only [he,h,ht,hu]

theorem exp_boundary (hg : PrimitiveGRH) (hχ : χ ≠ 1)
    {z : ℂ} (hz : Tendsto (weighted χ 1) atTop (𝓝 z)) :
    Complex.exp z = χ.LFunction 1 := by
  have ht : ContinuousAt (fun s : ℝ => χ.LFunction s) 1 :=
    (χ.differentiableAt_LFunction _ (.inr hχ)).continuousAt.comp
      Complex.continuous_ofReal.continuousAt
  have hu : Tendsto (fun s : ℝ => χ.LFunction s) (𝓝[>] 1) (𝓝 (χ.LFunction 1)) := by
    simpa using (ht.continuousWithinAt (s := Set.Ioi 1)).tendsto
  refine tendsto_nhds_unique (boundary_value χ hg hχ hz).cexp (hu.congr' ?_)
  filter_upwards [eventually_mem_nhdsWithin] with s hs
  have hr : 1 < (s:ℂ).re := hs
  rw [χ.LFunction_eq_LSeries hr]
  exact (χ.LSeries_eq_exp_LSeries hr).symm

omit [NeZero q] in
theorem at_one (N : ℕ) :
    weighted χ 1 N =
      ∑ n ∈ Icc 2 N, χ n * (vonMangoldt n : ℂ) / (n * (Real.log n : ℂ)) := by
  by_cases hn : 1 ≤ N
  · rw [weighted, ← insert_Icc_add_one_left_eq_Icc hn, sum_insert (by simp)]
    simp only [vonMangoldt_apply_one, Complex.ofReal_zero, mul_zero, zero_mul, zero_add]
    refine sum_congr rfl fun n _ => ?_
    simp only [weight, Real.rpow_neg_one, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_natCast, div_eq_mul_inv, mul_inv]
  have e : N = 0 := by omega
  simp [e, weighted]

end LogL

/-- A logarithm of L(1,χ) selected by approaching along the real axis from
the right. The prime powers are ordered by size and the cutoff is inclusive. -/
theorem log_L_one_truncation (hg : PrimitiveGRH) (hχ : χ ≠ 1) :
    ∃ z : ℂ, Complex.exp z = χ.LFunction 1 ∧
      Tendsto (fun N : ℕ => ∑ n ∈ Icc 2 N, χ n * (vonMangoldt n : ℂ) /
        (n * (Real.log n : ℂ))) atTop (𝓝 z) ∧
      ∀ N : ℕ, 64 ≤ N →
        ‖z - ∑ n ∈ Icc 2 N, χ n * (vonMangoldt n : ℂ) / (n * (Real.log n : ℂ))‖ ≤
          2 * 10^19 * Real.log (3 * (q:ℝ) * N)^2 / (Real.sqrt N * Real.log N) := by
  obtain ⟨z,hz⟩ := LogL.ordered_limit χ hg hχ
  refine ⟨z, LogL.exp_boundary χ hg hχ hz, hz.congr' (Eventually.of_forall (LogL.at_one χ)), ?_⟩
  intro N hN
  rw [← LogL.at_one]
  exact LogL.tail χ hg hχ le_rfl hz hN

end
end GRHDeep
