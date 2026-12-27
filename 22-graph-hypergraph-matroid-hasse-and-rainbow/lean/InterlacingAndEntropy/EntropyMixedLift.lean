module
public import InterlacingAndEntropy.EntropyMixedNorm
public import Mathlib.Tactic.LinearCombination

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Mixed
open Finset Matrix


open scoped Matrix.Norms.L2Operator ComplexOrder
variable {V E Ω : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype Ω]

omit [Fintype V] [DecidableEq V] in
theorem list_psd (v : E → Ω → V → ℂ) {w : E → Ω → ℝ} (hw : Matching.Law w) :
    ∀ A ∈ meanList w v, A.PosSemidef := by
  intro A hA
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hA
  exact mean_psd _ _ (hw.1 _)

omit [Fintype V] [DecidableEq V] in
theorem list_sum (v : E → Ω → V → ℂ) (w : E → Ω → ℝ) :
    (meanList w v).sum = ∑ j, mean (fun i => (w j i : ℂ)) (v j) := by
  unfold meanList
  rw [List.sum_ofFn]
  exact Fintype.sum_equiv (Fintype.equivFin E).symm _ _ fun i => rfl

omit [DecidableEq V] in
theorem list_trace (v : E → Ω → V → ℂ) (w : E → Ω → ℝ) {δ : ℝ}
    (ht : ∀ j, (mean (fun i => (w j i : ℂ)) (v j)).trace.re ≤ δ) :
    ∀ A ∈ meanList w v, A.trace.re ≤ δ := by
  intro A hA
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hA
  exact ht _

variable (v : E → V → ℝ) (r : ℕ)

def lifted (e : E) (j : Fin r) (x : V × Fin r) : ℂ :=
  if j = x.2 then ((Real.sqrt r * v e x.1 : ℝ) : ℂ) else 0

def flat (_ : E) (_ : Fin r) : ℝ := (r : ℝ)⁻¹

omit [Fintype E] in
theorem flat_law (hr : 0 < r) : Matching.Law (flat (E := E) r) :=
  ⟨fun _ _ => by unfold flat; positivity, fun _ => by simp [flat, hr.ne']⟩

omit [Fintype E] [Fintype V] [DecidableEq V] in
theorem lift_entry (e : E) (j : Fin r) (x y : V × Fin r) :
    vecMulVec (lifted v r e j) (star (lifted v r e j)) x y =
    if j = x.2 ∧ j = y.2 then (r : ℂ) * ((v e x.1 : ℂ) * (v e y.1 : ℂ)) else 0 := by
  rw [vecMulVec_apply, Pi.star_apply]
  by_cases hx : j = x.2
  · by_cases hy : j = y.2
    · unfold lifted
      rw [ite_eq_left hx, ite_eq_left hy, ite_eq_left ⟨hx,hy⟩, Complex.star_def, Complex.conj_ofReal]
      simp only [Complex.ofReal_mul]
      have hs : ((Real.sqrt r : ℝ) : ℂ) ^ 2 = (r : ℂ) := by
        exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
      linear_combination (v e x.1 : ℂ) * (v e y.1 : ℂ) * hs
    · simp [lifted, hy]
  · simp [lifted, hx]

omit [Fintype E] [Fintype V] [DecidableEq V] in
theorem lift_mean (hr : 0 < r) (e : E) :
    mean (fun j => (flat r e j : ℂ)) (lifted v r e) =
      blockDiagonal (fun _ : Fin r => (vecMulVec (v e) (v e)).map Complex.ofRealHom) := by
  ext x y
  simp only [mean, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, lift_entry,
    blockDiagonal_apply, Matrix.map_apply]
  rw [vecMulVec_apply]
  rw [sum_eq_single x.2]
  · by_cases he : x.2 = y.2
    · simp [flat, he, inv_mul_cancel_left₀ (by exact_mod_cast hr.ne' : (r : ℂ) ≠ 0)]
    · simp [he]
  · intro j _ hj
    simp [hj]
  · simp

omit [Fintype V] in
theorem lift_sum (hr : 0 < r) (hv : ∑ e, vecMulVec (v e) (v e) = 1) :
    (meanList (flat r) (lifted v r)).sum = 1 := by
  rw [list_sum]
  change (∑ e, mean (fun j => (flat r e j : ℂ)) (lifted v r e)) = _
  simp_rw [lift_mean v r hr]
  ext x y
  simp only [Matrix.sum_apply, blockDiagonal_apply, Matrix.map_apply]
  by_cases h : x.2 = y.2
  · simp only [ite_eq_left h, ← map_sum]
    have ht := congrArg (fun M : Matrix V V ℝ => M x.1 y.1) hv
    simp only [Matrix.sum_apply] at ht
    rw [ht]
    simp [Matrix.one_apply, Prod.ext_iff, h, apply_ite]
  · simp [h, Prod.ext_iff]

omit [DecidableEq V] [Fintype E] in
theorem lift_trace (hr : 0 < r) (e : E) :
    (mean (fun j => (flat r e j : ℂ)) (lifted v r e)).trace.re =
      r * ∑ i, v e i ^ 2 := by
  rw [lift_mean v r hr e, trace_blockDiagonal, sum_const, card_univ, Fintype.card_fin]
  simp [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, vecMulVec_apply, pow_two,
    Complex.re_sum]

def piece (f : E → Fin r) (j : Fin r) : Matrix V V ℝ :=
  ∑ e with f e = j, vecMulVec (v e) (v e)

omit [Fintype V] [DecidableEq V] in
theorem piece_psd (f : E → Fin r) (j : Fin r) : (piece v r f j).PosSemidef := by
  apply posSemidef_sum
  intro e _
  simpa using posSemidef_vecMulVec_self_star (v e)

omit [Fintype V] [DecidableEq V] in
theorem sample_lift (f : E → Fin r) :
    sample (lifted v r) f =
      blockDiagonal (fun j => (r : ℂ) • (piece v r f j).map Complex.ofRealHom) := by
  ext x y
  simp only [sample, Matrix.sum_apply, lift_entry, blockDiagonal_apply]
  by_cases h : x.2 = y.2
  · rw [ite_eq_left h, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
    simp only [piece, Matrix.sum_apply, sum_filter, vecMulVec_apply, map_sum, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    by_cases ht : f e = x.2
    · simp [ht, h]
    · simp [ht]
  · refine (sum_eq_zero fun e _ => ?_).trans (ite_eq_right h).symm
    exact ite_eq_right fun ht => h (ht.1.symm.trans ht.2)

theorem lift_norm {c : ℝ} (hc : 0 ≤ c) (hr : 0 < r) (f : E → Fin r)
    (ht : Matching.Cap (sample (lifted v r) f).charpoly c) (j : Fin r) :
    ‖piece v r f j‖ ≤ c / r := by
  rw [sample_lift] at ht
  apply cap_norm_real (piece_psd v r f j) (by positivity)
  apply scale_cap (by exact_mod_cast hr : (0 : ℝ) < r)
  rw [Complex.ofReal_natCast]
  exact block_cap ht j

end InterlacingAndEntropy.Mixed
