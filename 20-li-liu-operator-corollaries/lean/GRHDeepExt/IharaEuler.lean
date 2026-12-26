module

public import GRHDeepExt.IharaBlocks
public import GRHDeep.LogLEuler

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeepExt.Euler
noncomputable section
open GRHPillars GRHDeep Finset ArithmeticFunction Filter
open scoped Topology Classical

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- A second Abel summation divides the bound for a finite tail of the
logarithmic derivative by the logarithm of its lower endpoint. -/
theorem log_tail (hg : PrimitiveGRH) (hχ : χ ≠ 1) {N K : ℕ} (hN : 64 ≤ N) (hk : N ≤ K) :
    ‖LogL.weighted χ 1 K - LogL.weighted χ 1 N‖ ≤ Ihara.budget q N / Real.log N := by
  let F (n : ℕ) := LogL.weighted χ 1 n - LogL.weighted χ 1 N
  let D (n : ℕ) := Ihara.weighted χ 1 n - Ihara.weighted χ 1 N
  let w (n : ℕ) := (Real.log n)⁻¹
  let B := Ihara.budget q N
  have hb (n : ℕ) (hn : N ≤ n) : ‖D n‖ ≤ B := Ihara.finite_tail χ hg hχ le_rfl hN hn
  have hl (n : ℕ) (hn : N ≤ n) : 0 < Real.log n :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have he (n : ℕ) :
      F (n+1) - D (n+1) * (w (n+1) : ℂ) = F n - D n * (w n : ℂ) +
        D n * ((w n - w (n+1) : ℝ) : ℂ) := by
    unfold F D
    rw [show LogL.weighted χ 1 (n+1) = LogL.weighted χ 1 n +
        χ (n+1 : ℕ) * (vonMangoldt (n+1) : ℂ) * LogL.weight 1 (n+1) from
      sum_Icc_succ_top (by omega) (fun i => χ i * (vonMangoldt i : ℂ) * (LogL.weight 1 i : ℂ))]
    rw [show Ihara.weighted χ 1 (n+1) = Ihara.weighted χ 1 n +
        χ (n+1 : ℕ) * (vonMangoldt (n+1) : ℂ) * Ihara.weight 1 (n+1) from
      sum_Icc_succ_top (by omega) (fun i => χ i * (vonMangoldt i : ℂ) * (Ihara.weight 1 i : ℂ))]
    rw [show LogL.weight 1 (n+1) = Ihara.weight 1 (n+1) * w (n+1) from div_eq_mul_inv _ _,
      Complex.ofReal_mul, Complex.ofReal_sub]
    ring
  have ht (n : ℕ) (hn : N ≤ n) :
      ‖F n - D n * (w n : ℂ)‖ ≤ B * (w N - w n) := by
    induction n, hn using Nat.le_induction with
    | base => simp [F,D]
    | succ n hn ih =>
      have hw : 0 ≤ w n - w (n+1) := sub_nonneg.mpr
        (inv_anti₀ (hl n hn) (Real.log_le_log (by exact_mod_cast (show 0 < n by omega))
          (Nat.cast_le.mpr (Nat.le_succ n))))
      rw [he]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw]
      exact (add_le_add ih (mul_le_mul_of_nonneg_right (hb n hn) hw)).trans_eq (by ring)
  have hw : 0 ≤ w K := (inv_pos.mpr (hl K hk)).le
  refine (norm_le_norm_sub_add (F K) (D K * (w K : ℂ))).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw]
  exact (add_le_add (ht K hk) (mul_le_mul_of_nonneg_right (hb K hk) hw)).trans_eq
    (by change B * (w N - w K) + B * w K = B / Real.log N; unfold w; ring)

theorem log_error (hg : PrimitiveGRH) (hχ : χ ≠ 1) {z : ℂ}
    (hz : Tendsto (LogL.weighted χ 1) atTop (𝓝 z)) {N : ℕ} (hN : 64 ≤ N) :
    ‖LogL.primeLog χ N - z‖ ≤ 5 * 10^17 * Real.log (3 * (q:ℝ) * N) / Real.sqrt N := by
  have ht : ‖z - LogL.weighted χ 1 N‖ ≤ Ihara.budget q N / Real.log N := by
    apply le_of_tendsto (hz.sub_const _).norm
    filter_upwards [eventually_ge_atTop N] with K hK
    exact log_tail χ hg hχ hN hK
  have hn : (64:ℝ) ≤ N := by exact_mod_cast hN
  have hq : (1:ℝ) ≤ q := by exact_mod_cast Nat.pos_of_neZero q
  have hp : 0 < Real.log N := Real.log_pos (by linarith)
  have hl : 1 ≤ Real.log (3 * (q:ℝ) * N) := one_le_log (by nlinarith only [hn,hq])
  have h3 : Real.log (3 * (N:ℝ)) ≤ 2 * Real.log N := by
    rw [Real.log_mul (by norm_num) (by positivity), two_mul]
    exact add_le_add (Real.log_le_log (by norm_num) (by linarith)) le_rfl
  rw [norm_sub_rev] at ht
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (LogL.primeLog_error χ (by omega : 1 ≤ N)) ht).trans ?_)
  unfold Ihara.budget
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h3 (zero_le_one.trans hl),
    mul_le_mul_of_nonneg_right hl hp.le, hp]

end
end GRHDeepExt.Euler
