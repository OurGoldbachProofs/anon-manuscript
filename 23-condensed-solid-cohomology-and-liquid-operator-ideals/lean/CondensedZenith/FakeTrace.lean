import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.Rank

/-! A trace test for a real matrix of small rank. -/

noncomputable section
open Matrix Module Finset
namespace CondensedZenith.Fake

variable {ι : Type} [Fintype ι]

def energy (A : Matrix ι ι ℝ) := (Aᵀ * A).trace

lemma energy_eq (A : Matrix ι ι ℝ) : energy A = ∑ i, ∑ j, (A j i)^2 := by
  simp [energy,Matrix.trace,Matrix.mul_apply,pow_two]

lemma energy_nonneg (A : Matrix ι ι ℝ) : 0 ≤ energy A := by
  rw [energy_eq]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma cauchy_trace (A B : Matrix ι ι ℝ) :
    ((Aᵀ * B).trace)^2 ≤ energy A * energy B := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (ι × ι))
    (fun p => A p.2 p.1) (fun p => B p.2 p.1)
  rw [energy_eq,energy_eq]
  simpa only [Fintype.sum_prod_type,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    Matrix.transpose_apply] using h

set_option maxHeartbeats 800000 in
theorem trace_rank_bound (A : Matrix ι ι ℝ) : A.trace^2 ≤ A.rank * energy A := by
  classical
  let b := EuclideanSpace.basisFun ι ℝ
  let f := A.toLin b.toBasis b.toBasis
  let S := LinearMap.range f
  let p := S.starProjection.toLinearMap
  let P := LinearMap.toMatrix b.toBasis b.toBasis p
  have hp : LinearMap.IsProj S p := by
    refine ⟨fun x => ?_,fun x hx => Submodule.starProjection_eq_self_iff.mpr hx⟩
    exact (S.orthogonalProjectionOnto x).property
  have hP : Pᵀ = P := by
    have hm : P.IsHermitian := by
      apply (Matrix.isSymmetric_toLin_iff b).mp
      rw [show P = _ from rfl,Matrix.toLin_toMatrix]
      exact S.starProjection_isSymmetric
    ext i j
    simpa using congrFun (congrFun hm.eq i) j
  have hi : P * P = P := by
    unfold P
    rw [← LinearMap.toMatrix_comp]
    exact congrArg _ (LinearMap.ext fun x => hp.map_id _ (hp.map_mem x))
  have hA : P * A = A := by
    have he : LinearMap.toMatrix b.toBasis b.toBasis f = A :=
      LinearMap.toMatrix_toLin _ _ _
    rw [← he]
    unfold P
    rw [← LinearMap.toMatrix_comp]
    exact congrArg _ (LinearMap.ext fun x => hp.map_id _ (LinearMap.mem_range_self f x))
  have htr : P.trace = A.rank := by
    rw [Matrix.rank_eq_finrank_range_toLin A b.toBasis b.toBasis]
    exact (LinearMap.trace_eq_matrix_trace ℝ b.toBasis p).symm.trans hp.trace
  have h := cauchy_trace P A
  unfold energy at h
  rw [hP,hA,hi,htr] at h
  exact h

theorem contract (P A : Matrix ι ι ℝ) (ht : Pᵀ = P) (hi : P * P = P) :
    energy (P * A) ≤ energy A := by
  have h := energy_nonneg (A-P*A)
  unfold energy at h ⊢
  rw [transpose_sub,transpose_mul,ht,sub_mul,mul_sub,mul_sub,Matrix.mul_assoc Aᵀ P,
    Matrix.mul_assoc Aᵀ P,← Matrix.mul_assoc P P,hi,trace_sub,trace_sub,trace_sub] at h
  rw [transpose_mul,ht,Matrix.mul_assoc,← Matrix.mul_assoc P P,hi]
  linarith only [h]

end CondensedZenith.Fake
