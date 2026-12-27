module
public import InterlacingAndEntropy.EntropyMixedDefs
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Mixed
open Finset Matrix


variable {V : Type} [Fintype V] [DecidableEq V]

def updated (M : Matrix V V ℂ) (u v : V → ℂ) (t : ℂ) (s : Finset V) : Matrix V V ℂ :=
  Matrix.of fun i => if i ∈ s then M i + (t * u i) • v else M i

omit [Fintype V] in
theorem updated_insert (M : Matrix V V ℂ) (u v : V → ℂ) (t : ℂ)
    (s : Finset V) (i : V) :
    updated M u v t (insert i s) =
    (updated M u v t s).updateRow i (M i + (t * u i) • v) := by
  ext j k
  by_cases h : j = i
  · subst j
    rw [updateRow_self]
    simp [updated]
  · rw [updateRow_ne h]
    simp [updated, h]

omit [Fintype V] in
theorem updated_out (M : Matrix V V ℂ) (u v : V → ℂ) (t : ℂ)
    {s : Finset V} {i : V} (hi : i ∉ s) : updated M u v t s i = M i := by
  funext j
  simp [updated, hi]

theorem frozen (M : Matrix V V ℂ) (u v : V → ℂ) (t : ℂ) (i : V)
    (s : Finset V) (hi : i ∉ s) :
    ((updated M u v t s).updateRow i v).det = (M.updateRow i v).det := by
  induction s using Finset.induction_on with
  | empty =>
    have he : updated M u v t ∅ = M := by ext; simp [updated]
    rw [he]
  | @insert j s hj ih =>
    have hne : j ≠ i := fun h => hi (mem_insert.mpr (.inl h.symm))
    have h := det_updateRow_add_smul_self ((updated M u v t s).updateRow i v) hne (t * u j)
    rw [updateRow_ne hne, updated_out _ _ _ _ hj, updateRow_self] at h
    rw [updated_insert, updateRow_comm _ hne, h, ih (fun h' => hi (mem_insert.mpr (.inr h')))]

theorem updated_det (M : Matrix V V ℂ) (u v : V → ℂ) (t : ℂ) (s : Finset V) :
    (updated M u v t s).det = M.det + t * ∑ i ∈ s, u i * (M.updateRow i v).det := by
  induction s using Finset.induction_on with
  | empty =>
    have he : updated M u v t ∅ = M := by ext; simp [updated]
    simp [he]
  | @insert i s hi ih =>
    have he : (updated M u v t s).updateRow i (M i) = updated M u v t s := by
      simpa only [updated_out _ _ _ _ hi] using updateRow_eq_self (updated M u v t s) i
    rw [updated_insert, det_updateRow_add, he, det_updateRow_smul, frozen _ _ _ _ _ _ hi,
      ih, sum_insert hi]
    ring

theorem rank_one_affine (M : Matrix V V ℂ) (u v : V → ℂ) (t : ℂ) :
    (M + t • vecMulVec u v).det = M.det + t * ∑ i, u i * (M.updateRow i v).det := by
  have he : updated M u v t univ = M + t • vecMulVec u v := by
    ext i j
    simp [updated, vecMulVec_apply, mul_assoc]
  rw [← he, updated_det]

theorem step_rank_one (M : Matrix V V ℂ) (u v : V → ℂ) :
    step (vecMulVec u v) Matrix.det M = (M - vecMulVec u v).det := by
  have h := ((hasDerivAt_id' (0 : ℂ)).mul_const
    (∑ i, u i * (M.updateRow i v).det)).const_add M.det
  unfold step
  simp_rw [rank_one_affine]
  rw [h.deriv, sub_eq_add_neg M, ← neg_one_smul ℂ (vecMulVec u v), rank_one_affine]
  ring

def slope (M A : Matrix V V ℂ) : ℂ :=
  ∑ σ : Equiv.Perm V, (Equiv.Perm.sign σ : ℤ) *
    ∑ i, (∏ j ∈ univ.erase i, M (σ j) j) * A (σ i) i

theorem det_derivative (M A : Matrix V V ℂ) :
    HasDerivAt (fun t : ℂ => (M + t • A).det) (slope M A) 0 := by
  simp only [Matrix.det_apply', slope, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  apply HasDerivAt.fun_sum
  intro σ _
  apply HasDerivAt.const_mul
  have h (i : V) (_ : i ∈ (univ : Finset V)) :
      HasDerivAt (fun t : ℂ => M (σ i) i + t * A (σ i) i) (A (σ i) i) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℂ)).mul_const (A (σ i) i)).const_add (M (σ i) i)
  simpa [smul_eq_mul] using HasDerivAt.fun_finsetProd h

theorem slope_sum {Ω : Type} [Fintype Ω] (M : Matrix V V ℂ)
    (w : Ω → ℂ) (A : Ω → Matrix V V ℂ) :
    slope M (∑ i, w i • A i) = ∑ i, w i * slope M (A i) := by
  simp only [slope, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

end InterlacingAndEntropy.Mixed
