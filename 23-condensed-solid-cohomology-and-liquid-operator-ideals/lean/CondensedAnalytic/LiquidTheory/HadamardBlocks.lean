import CondensedAnalytic.LiquidTheory.MixedCompression
import Mathlib.LinearAlgebra.Matrix.HadamardMatrix

/-! Sylvester matrices as row decompositions on lp. The input and output
coordinate sets can overlap and need not be initial segments. -/
noncomputable section
open Module Finset Filter
open scoped ENNReal Topology
namespace CondensedAnalytic.LiquidTheory.Mixed
variable {p q : ℝ≥0∞} {n m : ℕ}
open scoped Kronecker

abbrev Signs (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

theorem signs_two : (show Signs 2 from !![(1:ℝ),1;1,-1]).IsHadamard := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [Unitary.mem_iff]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]

theorem sylvester (k : ℕ) : ∃ W : Signs (2^k), W.IsHadamard := by
  induction k with
  | zero =>
    rw [pow_zero]
    refine ⟨1,?_⟩
    constructor
    · intro i j
      rw [Subsingleton.elim i j, Matrix.one_apply_eq]
      exact one_mem _
    · simp
    · simp
  | succ k ih =>
    obtain ⟨W,h⟩ := ih
    rw [pow_succ]
    exact ⟨_,(h.kronecker signs_two).reindex finProdFinEquiv finProdFinEquiv⟩

variable {W : Signs n}

theorem sign_norm (hw : W.IsHadamard) (i j : Fin n) : ‖W i j‖ = 1 := by
  have h := (Unitary.mem_iff.mp (hw.apply_mem i j)).1
  rw [star_trivial,← sq] at h
  rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs,h,Real.sqrt_one]

theorem orthogonal_rows (hw : W.IsHadamard) (i j : Fin n) :
    ∑ l, W i l * W j l = if i = j then (n:ℝ) else 0 := by
  have h := congrArg (fun A : Signs n => A i j) hw.mul_conjTranspose
  simpa [Matrix.mul_apply,Matrix.one_apply] using h

variable [Fact (1 ≤ p)] [Fact (1 ≤ q)]

abbrev coord (p : ℝ≥0∞) [Fact (1 ≤ p)] := lp.evalCLM ℝ (fun _ : ℕ => ℝ) p

def probe (p : ℝ≥0∞) [Fact (1 ≤ p)] (e : Fin n ↪ ℕ) (W : Signs n) (l : Fin n) :
    LSeq p →L[ℝ] ℝ := (n:ℝ)⁻¹ • ∑ j, W j l • coord p (e j)

lemma probe_apply (e : Fin n ↪ ℕ) (W : Signs n) (l : Fin n) (x : LSeq p) :
    probe p e W l x = (n:ℝ)⁻¹ * ∑ j, W j l * x (e j) := by
  rw [probe,_root_.smul_apply,_root_.sum_apply]
  simp only [_root_.smul_apply,smul_eq_mul]
  rfl

lemma probe_norm (p : ℝ≥0∞) [Fact (1 ≤ p)] (e : Fin n ↪ ℕ) (hw : W.IsHadamard)
    (l : Fin n) : ‖probe p e W l‖ ≤ (n:ℝ) ^ (-rho p) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt l.isLt
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [probe_apply,norm_mul,Real.norm_eq_abs,abs_inv,abs_of_pos hn]
  have he : ‖∑ j, W j l * x (e j)‖ ≤ ∑ j, ‖x (e j)‖ := by
    apply (norm_sum_le _ _).trans
    exact sum_le_sum fun j _ => by rw [norm_mul,sign_norm hw,one_mul]
  refine (mul_le_mul_of_nonneg_left (he.trans (sample_one e x)) (by positivity :
    0 ≤ (n:ℝ)⁻¹)).trans ?_
  rw [Real.rpow_sub hn, Real.rpow_one, Real.rpow_neg hn.le]
  exact le_of_eq (by field_simp)

lemma recover (e : Fin n ↪ ℕ) (hw : W.IsHadamard) (i : Fin n) (x : LSeq p) :
    ∑ l, W i l * probe p e W l x = x (e i) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ((Nat.zero_le _).trans_lt i.isLt))
  calc
    _ = (n:ℝ)⁻¹ * ∑ l, ∑ j, W i l * W j l * x (e j) := by
      rw [mul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [probe_apply,mul_left_comm (W i l),mul_sum]
      simp only [mul_assoc]
    _ = _ := by
      rw [sum_comm]
      simp_rw [← sum_mul,orthogonal_rows hw]
      simp [hn]

end CondensedAnalytic.LiquidTheory.Mixed
