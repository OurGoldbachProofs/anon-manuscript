import CondensedAnalytic.OperatorIdeals.C1Assemble

/-! Passage from the finite rectangular estimate to two finite
sums on real normed spaces. No nonvanishing assumption on the atoms. -/
noncomputable section
namespace CondensedAnalytic.OperatorIdeals.C1
open CondensedAnalytic.LiquidTheory.Price CondensedAnalytic.LiquidTheory.Approx Finset
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

def normalized (φ : E →L[ℝ] ℝ) := ‖φ‖⁻¹ • φ

lemma normalized_le (φ : E →L[ℝ] ℝ) : ‖normalized φ‖ ≤ 1 := by
  by_cases he : φ = 0
  · simp [he,normalized]
  rw [normalized,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ ‖φ‖⁻¹),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr he)]

lemma undo (φ : E →L[ℝ] ℝ) (x : E) : ‖φ‖ * normalized φ x = φ x := by
  by_cases he : φ = 0
  · simp [he]
  rw [normalized,smul_apply,smul_eq_mul,← mul_assoc,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr he),one_mul]

def factor (φ : ℕ → E →L[ℝ] ℝ) (s : ℕ → F) (ψ : ℕ → F →L[ℝ] ℝ) (i j : ℕ) :=
  ‖φ i‖ * normalized (ψ j) (s i)

lemma factored (φ : ℕ → E →L[ℝ] ℝ) (s : ℕ → F) (ψ : ℕ → F →L[ℝ] ℝ)
    (t : ℕ → G) (I J : Finset ℕ) :
    (CondensedAnalytic.LiquidTheory.Approx.partialSum ψ t J).comp (CondensedAnalytic.LiquidTheory.Approx.partialSum φ s I) =
      block (fun i => normalized (φ i)) (factor φ s ψ) (fun j => ‖ψ j‖ • t j) I J := by
  ext x
  simp only [CondensedAnalytic.LiquidTheory.Approx.partialSum,atoms,ContinuousLinearMap.comp_apply,
    block,bill,column,_root_.sum_apply,ContinuousLinearMap.smulRight_apply,
    map_sum,smul_apply,map_smul,smul_sum,sum_mul,sum_smul,smul_eq_mul,smul_smul,factor]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  have he : φ i x * ψ j (s i) =
      ‖φ i‖ * normalized (ψ j) (s i) * normalized (φ i) x * ‖ψ j‖ := by
    calc
      _ = (‖φ i‖ * normalized (φ i) x) * (‖ψ j‖ * normalized (ψ j) (s i)) := by rw [undo,undo]
      _ = _ := by ring
  rw [he]

theorem finiteProduct (h : Selection) (φ : ℕ → E →L[ℝ] ℝ) (s : ℕ → F) (ψ : ℕ → F →L[ℝ] ℝ)
    (t : ℕ → G) (I J : Finset ℕ) :
    Fits ((CondensedAnalytic.LiquidTheory.Approx.partialSum ψ t J).comp (CondensedAnalytic.LiquidTheory.Approx.partialSum φ s I))
      (improved * credit (size φ s) I * credit (size ψ t) J) := by
  rw [factored]
  refine finiteBlock h (size_nn φ s) (size_nn ψ t) (fun i => normalized_le _) ?_ ?_ _ _
  · intro j
    simp only [size,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),le_refl]
  intro i j
  rw [factor,abs_mul,abs_of_nonneg (norm_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [← Real.norm_eq_abs]
  exact ((normalized (ψ j)).le_opNorm (s i)).trans
    (mul_le_of_le_one_left (norm_nonneg _) (normalized_le _))

end CondensedAnalytic.OperatorIdeals.C1
