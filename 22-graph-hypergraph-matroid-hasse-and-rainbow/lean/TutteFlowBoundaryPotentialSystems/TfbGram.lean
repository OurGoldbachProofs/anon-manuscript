import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Tfb

namespace Weights

variable {D E : Type}

noncomputable def gram (A : Matrix E D ℝ) [Fintype E] [DecidableEq E] (w : E → ℝ) :=
  A.transpose * Matrix.diagonal w * A

theorem sum_gram (A : Matrix E D ℝ) [Fintype E] [DecidableEq E] (w : E → ℝ) :
    gram A w = ∑ e, w e • Matrix.vecMulVec (A e) (A e) := by
  ext i j
  rw [gram, Matrix.mul_apply, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro e _
  rw [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]
  ring

variable [Fintype D]

section Rank
variable [DecidableEq D]

theorem determinant_update {M : Matrix D D ℝ} (hM : M.PosDef) (t : ℝ) (v : D → ℝ) :
    (M + t • Matrix.vecMulVec v v).det =
      M.det * (1 + t * dotProduct v (M⁻¹.mulVec v)) := by
  have row : t • Matrix.vecMulVec v v =
      Matrix.replicateCol Unit v * Matrix.replicateRow Unit (t • v) := by
    ext i j
    simp [Matrix.mul_apply, Matrix.vecMulVec_apply]
    ring
  have col : M⁻¹ * Matrix.replicateCol Unit v = Matrix.replicateCol Unit (M⁻¹.mulVec v) := by
    ext i j
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [row, Matrix.det_add_replicateCol_mul_replicateRow (isUnit_iff_ne_zero.mpr hM.det_pos.ne'),
    Matrix.mul_assoc, col, Matrix.det_unique (n := Unit), Matrix.add_apply, Matrix.one_apply_eq,
    Matrix.replicateRow_mul_replicateCol_apply, smul_dotProduct, smul_eq_mul]

theorem determinant_increase {M : Matrix D D ℝ} (hM : M.PosDef) {t : ℝ} (ht : 0 ≤ t)
    (v : D → ℝ) :
    (M + t • Matrix.vecMulVec v v).PosDef ∧ M.det ≤ (M + t • Matrix.vecMulVec v v).det := by
  constructor
  · apply hM.add_posSemidef
    have h : (Matrix.vecMulVec v v).PosSemidef := by
      simpa using Matrix.posSemidef_vecMulVec_self_star v
    exact h.smul ht
  · have h : 0 ≤ dotProduct v (M⁻¹.mulVec v) := by
      simpa using hM.inv.posSemidef.dotProduct_mulVec_nonneg v
    rw [determinant_update hM]
    exact le_mul_of_one_le_right hM.det_pos.le (le_add_of_nonneg_right (mul_nonneg ht h))

theorem add_rows {M : Matrix D D ℝ} (hM : M.PosDef) (A : Matrix E D ℝ)
    {w : E → ℝ} (hw : ∀ e, 0 < w e) (S : Finset E) :
    (M + ∑ e ∈ S, w e • Matrix.vecMulVec (A e) (A e)).PosDef ∧
    M.det ≤ (M + ∑ e ∈ S, w e • Matrix.vecMulVec (A e) (A e)).det := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hM
  | @insert e S he ih =>
    rw [Finset.sum_insert he, add_comm (w e • _), ← add_assoc]
    have bound := determinant_increase ih.1 (hw e).le (A e)
    exact ⟨bound.1, ih.2.trans bound.2⟩

variable [Fintype E] [DecidableEq E]

theorem det_basis_le (A : Matrix E D ℝ) (T : D → E) (inj : Function.Injective T)
    (nonsing : (A.submatrix T id).det ≠ 0) {w : E → ℝ} (hw : ∀ e, 0 < w e) :
    (gram A w).PosDef ∧
    (A.submatrix T id).det ^ 2 * (∏ d, w (T d)) ≤ (gram A w).det := by
  let B := A.submatrix T id
  have pos : (gram B (w ∘ T)).PosDef := by
    rw [gram, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.PosDef.diagonal fun d => hw (T d)).conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_of_det_ne_zero nonsing)
  have det : (gram B (w ∘ T)).det = (A.submatrix T id).det ^ 2 * (∏ d, w (T d)) := by
    rw [gram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
    simp only [B, Function.comp_apply]
    ring
  let S := Finset.univ.image T
  have eq : gram A w = gram B (w ∘ T) +
      ∑ e ∈ Finset.univ \ S, w e • Matrix.vecMulVec (A e) (A e) := by
    rw [sum_gram, ← Finset.sum_sdiff (Finset.subset_univ S), add_comm, sum_gram]
    congr 1
    rw [show S = Finset.univ.image T from rfl, Finset.sum_image inj.injOn]
    rfl
  rw [eq, ← det]
  exact add_rows pos A hw _

end Rank

variable [Fintype E] [DecidableEq E]

theorem product_bound (T : Fin 3 → D → E)
    (inj : Function.Injective (fun p : Fin 3 × D => T p.1 p.2))
    {w : E → ℝ} (hw : ∀ e, 0 < w e) (cap : ∀ e, w e ≤ 1) :
    (∏ e, w e) ≤ ∏ i, ∏ d, w (T i d) := by
  let t := fun p : Fin 3 × D => T p.1 p.2
  have le : (∏ e, w e) ≤ ∏ e ∈ Finset.univ.image t, w e :=
    Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.subset_univ _)
      (fun e _ => (hw e).le) (fun e _ _ => cap e)
  rw [Finset.prod_image (show Set.InjOn t _ from inj.injOn),
    Fintype.prod_prod_type] at le
  exact le

theorem det_lower [DecidableEq D] (A : Matrix E D ℝ) (T : Fin 3 → D → E)
    (inj : Function.Injective (fun p : Fin 3 × D => T p.1 p.2))
    (nonsing : ∀ i, (A.submatrix (T i) id).det ≠ 0)
    {w : E → ℝ} (hw : ∀ e, 0 < w e) (cap : ∀ e, w e ≤ 1) :
    (gram A w).PosDef ∧
    (∏ i, (A.submatrix (T i) id).det ^ 2) * (∏ e, w e) ≤ (gram A w).det ^ 3 := by
  have ti (i : Fin 3) : Function.Injective (T i) := by
    intro a b hab
    exact congrArg Prod.snd (inj (a₁ := (i,a)) (a₂ := (i,b)) hab)
  refine ⟨(det_basis_le A _ (ti 0) (nonsing 0) hw).1, ?_⟩
  refine (mul_le_mul_of_nonneg_left (product_bound T inj hw cap)
    (Finset.prod_nonneg fun i _ => sq_nonneg (A.submatrix (T i) id).det)).trans ?_
  rw [← Finset.prod_mul_distrib]
  have step : (∏ i, (A.submatrix (T i) id).det ^ 2 * ∏ d, w (T i d)) ≤
      ∏ _i : Fin 3, (gram A w).det :=
    Finset.prod_le_prod₀ (fun i _ => mul_nonneg (sq_nonneg _)
      (Finset.prod_nonneg (fun d _ => (hw (T i d)).le)))
      (fun i _ => (det_basis_le A _ (ti i) (nonsing i) hw).2)
  simpa using step

end Weights

end Tfb
