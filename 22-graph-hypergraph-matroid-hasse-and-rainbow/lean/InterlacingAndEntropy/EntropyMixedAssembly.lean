module
public import InterlacingAndEntropy.EntropyMixedPartition
public import InterlacingAndEntropy.MixedBarrier

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Mixed
open Finset Matrix


open scoped Matrix.Norms.L2Operator ComplexOrder
variable {V E Ω : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The independent rank-one vector theorem with a positive-probability outcome. -/
theorem vector_bound [Fintype Ω] [DecidableEq Ω]
    (v : E → Ω → V → ℂ) (w : E → Ω → ℝ) (hw : Matching.Law w)
    {ε : ℝ} (hε : 0 < ε)
    (ht : ∀ e, (mean (fun i => (w e i : ℂ)) (v e)).trace.re ≤ ε)
    (hi : ∑ e, mean (fun i => (w e i : ℂ)) (v e) = 1) :
    ∃ f, (∀ e, 0 < w e (f e)) ∧ ‖sample v f‖ ≤ (1 + Real.sqrt ε) ^ 2 := by
  refine sample_norm v hw (sq_nonneg _) ?_
  intro t ht' hz
  exact ht'.not_ge (root_cap (meanList w v) hε (list_psd v hw)
    (list_trace v w ht) ((list_sum v w).trans hi) t hz)

/-- Every assignment yields disjoint fibres covering the index set. Empty fibres are allowed. -/
theorem partition_bound (v : E → V → ℝ) (r : ℕ) (hr : 0 < r)
    {ε : ℝ} (hv : ∑ e, vecMulVec (v e) (v e) = 1)
    (h : ∀ e, ∑ i, v e i ^ 2 ≤ ε) :
    ∃ f : E → Fin r, ∀ j, ‖piece v r f j‖ ≤ (1 / Real.sqrt r + Real.sqrt ε) ^ 2 := by
  rcases le_or_gt ε 0 with hε | hε
  · exact partition_zero v r hr hε h
  obtain ⟨hl, ht, hi⟩ := lift_inputs v r hr h hv
  refine lift_partition v r hr ?_
  intro t ht' hz
  exact ht'.not_ge (root_cap _ (mul_pos (by exact_mod_cast hr : (0 : ℝ) < r) hε) hl ht hi t hz)

theorem kadison_singer_partition (v : E → EuclideanSpace ℝ V) (r : ℕ) (hr : 0 < r)
    {ε : ℝ} (hv : ∑ e, vecMulVec (v e).ofLp (v e).ofLp = 1)
    (h : ∀ e, ‖v e‖ ^ 2 ≤ ε) :
    ∃ f : E → Fin r, ∀ j, ‖∑ e with f e = j, vecMulVec (v e).ofLp (v e).ofLp‖ ≤
      (1 / Real.sqrt r + Real.sqrt ε) ^ 2 := by
  exact partition_bound (fun e => (v e).ofLp) r hr hv
    (fun e => by simpa [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs] using h e)

theorem ks_two (v : E → EuclideanSpace ℝ V) {ε : ℝ} (hε : 0 ≤ ε)
    (hv : ∑ e, vecMulVec (v e).ofLp (v e).ofLp = 1)
    (h : ∀ e, ‖v e‖ ^ 2 ≤ ε) :
    ∃ f : E → Fin 2, ∀ j, ‖∑ e with f e = j, vecMulVec (v e).ofLp (v e).ofLp‖ ≤
      1 / 2 + Real.sqrt (2 * ε) + ε := by
  rw [← normalize_two hε]
  simpa using kadison_singer_partition v 2 (by decide) hv h

end InterlacingAndEntropy.Mixed
