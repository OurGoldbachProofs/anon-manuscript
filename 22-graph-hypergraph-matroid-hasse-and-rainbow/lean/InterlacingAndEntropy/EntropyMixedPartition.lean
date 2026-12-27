module
public import InterlacingAndEntropy.EntropyMixedLift

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Mixed
open Finset Matrix


open scoped Matrix.Norms.L2Operator ComplexOrder
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

theorem normalize_r {s : ℝ} (hs : 0 < s) (ε : ℝ) :
    (1 + Real.sqrt (s * ε)) ^ 2 / s = (1 / Real.sqrt s + Real.sqrt ε) ^ 2 := by
  have ht : Real.sqrt s ≠ 0 := (Real.sqrt_pos_of_pos hs).ne'
  rw [Real.sqrt_mul hs.le, div_eq_iff hs.ne']
  calc
    _ = ((1 / Real.sqrt s + Real.sqrt ε) * Real.sqrt s) ^ 2 := by
      rw [add_mul, div_mul_cancel₀ _ ht, mul_comm (Real.sqrt ε)]
    _ = _ := by rw [mul_pow, Real.sq_sqrt hs.le]

theorem normalize_two {ε : ℝ} (hε : 0 ≤ ε) :
    (1 / Real.sqrt 2 + Real.sqrt ε) ^ 2 = 1 / 2 + Real.sqrt (2 * ε) + ε := by
  rw [← normalize_r (by norm_num)]
  have hs := Real.sq_sqrt (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hε)
  nlinarith

variable (v : E → V → ℝ) (r : ℕ)

theorem lift_inputs (hr : 0 < r) {ε : ℝ} (h : ∀ e, ∑ i, v e i ^ 2 ≤ ε)
    (hv : ∑ e, vecMulVec (v e) (v e) = 1) :
    let l := meanList (flat r) (lifted v r)
    (∀ A ∈ l, A.PosSemidef) ∧ (∀ A ∈ l, A.trace.re ≤ r * ε) ∧ l.sum = 1 := by
  refine ⟨list_psd _ (flat_law r hr), list_trace _ _ ?_, lift_sum v r hr hv⟩
  intro e
  rw [lift_trace v r hr]
  exact mul_le_mul_of_nonneg_left (h e) (Nat.cast_nonneg r)

theorem partition_zero (hr : 0 < r) {ε : ℝ} (hε : ε ≤ 0) (h : ∀ e, ∑ i, v e i ^ 2 ≤ ε) :
    ∃ f : E → Fin r, ∀ j, ‖piece v r f j‖ ≤ (1 / Real.sqrt r + Real.sqrt ε) ^ 2 := by
  have hz (e : E) : v e = 0 := by
    have he : ∑ i, v e i ^ 2 = 0 :=
      le_antisymm ((h e).trans hε) (sum_nonneg fun _ _ => sq_nonneg _)
    exact funext fun i => sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg
      (fun _ _ => sq_nonneg _)).mp he i (mem_univ i))
  refine ⟨fun _ => ⟨0,hr⟩, fun j => ?_⟩
  have hu : piece v r (fun _ => ⟨0,hr⟩) j = 0 := by
    ext i k
    simp [piece, hz, Matrix.sum_apply]
  rw [hu, norm_zero]
  exact sq_nonneg _

theorem lift_partition [DecidableEq E] (hr : 0 < r) {ε : ℝ}
    (h : ∀ t : ℝ, (1 + Real.sqrt (r * ε)) ^ 2 < t →
      mixed (meanList (flat r) (lifted v r)) ((t : ℂ) • (1 : Matrix (V × Fin r) (V × Fin r) ℂ)) ≠ 0) :
    ∃ f : E → Fin r, ∀ j, ‖piece v r f j‖ ≤ (1 / Real.sqrt r + Real.sqrt ε) ^ 2 := by
  obtain ⟨f, _, hf⟩ := sample_select (lifted v r) (flat_law r hr) _ h
  exact ⟨f, fun j => (lift_norm v r (sq_nonneg _) hr f hf j).trans_eq
    (normalize_r (by exact_mod_cast hr) ε)⟩

end InterlacingAndEntropy.Mixed
