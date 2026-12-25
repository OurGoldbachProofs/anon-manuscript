import CondensedAnalytic.LiquidTheory.NuclearStripes

/-! The normalized comparison is pointwise and survives summation
along an entire row or column. -/
noncomputable section
open Filter Finset CondensedAnalytic.LiquidTheory.Spectrum CondensedAnalytic.LiquidTheory.Approx
open scoped Topology
namespace CondensedAnalytic.LiquidTheory.ProductIdeal
variable {p q r a b : ℝ} {u v x y : ℕ → ℝ}
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {A : E →L[ℝ] F} {D : F →L[ℝ] G}
  {φ : ℕ → E →L[ℝ] ℝ} {s : ℕ → F} {ψ : ℕ → F →L[ℝ] ℝ} {t : ℕ → G}

def side (x y : ℕ → ℝ) := {z : ℕ × ℕ | y z.2 ≤ x z.1}

lemma cut_bound [CompleteSpace G] (hp : 0 < p) (hq : 0 < q) (hq' : q ≤ 1)
    (he : r⁻¹ = p⁻¹ + q⁻¹ - 1) (hu : ∀ i, 0 ≤ u i)
    (hx : Law p u x) (hy : Law q (size ψ t) y) (ht : Summable (atoms ψ t))
    (i : ℕ) (J : Set ℕ) (hj : ∀ j ∈ J, y j ≤ x i) :
    u i * ‖cut (atoms ψ t) J‖ ≤ magnitude p u * magnitude q (size ψ t) * x i ^ r⁻¹ := by
  let C := magnitude p u * magnitude q (size ψ t) * x i ^ r⁻¹
  have hc : 0 ≤ C := mul_nonneg (mul_nonneg (magnitude_nn _ hu)
    (magnitude_nn _ (size_nn _ _))) (Real.rpow_nonneg (hx.1 i) _)
  have h := (ht.indicator J).hasSum.const_smul (u i)
  have hv : ‖u i • cut (atoms ψ t) J‖ ≤ C * ∑' j, y j := by
    refine h.norm_le_of_bounded (hy.2.1.hasSum.mul_left C) ?_
    intro j
    by_cases hJ : j ∈ J
    · rw [Set.indicator_of_mem hJ,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hu i),atom_norm]
      exact pair_bound hp hq hq' he hu (size_nn _ _) hx hy i j (hj _ hJ)
    rw [Set.indicator_of_notMem hJ,smul_zero,norm_zero]
    exact mul_nonneg hc (hy.1 _)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hu _)] at hv
  exact hv.trans (mul_le_of_le_one_right hc hy.2.2.1)

theorem row_cost [CompleteSpace G] (hp : 0 < p) (hq : 0 < q) (hq' : q ≤ 1) (hr : 0 < r)
    (he : r⁻¹ = p⁻¹ + q⁻¹ - 1) (hx : Law p (size φ s) x) (hy : Law q (size ψ t) y)
    (ht : Summable (atoms ψ t)) :
    let v := size φ (rowVec (side x y) s (atoms ψ t))
    Moment v r ∧ ∑' i, v i ^ r ≤ (magnitude p (size φ s) * magnitude q (size ψ t))^r := by
  refine cost hr hx (mul_nonneg (magnitude_nn _ (size_nn _ _))
    (magnitude_nn _ (size_nn _ _))) (size_nn _ _) fun i => ?_
  refine le_trans ?_ (cut_bound hp hq hq' he (size_nn _ _) hx hy ht i (row (side x y) i)
    fun _ h => h)
  unfold size rowVec
  rw [mul_assoc,mul_comm ‖s i‖]
  exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)

omit [NormedSpace ℝ G] in
theorem column_cost [CompleteSpace F] (hp : 0 < p) (hq : 0 < q) (hp' : p ≤ 1) (hr : 0 < r)
    (he : r⁻¹ = p⁻¹ + q⁻¹ - 1) (hx : Law p (size φ s) x) (hy : Law q (size ψ t) y)
    (hs : Summable (atoms φ s)) :
    let v := size (colFun (side x y) (atoms φ s) ψ) t
    Moment v r ∧ ∑' i, v i ^ r ≤ (magnitude p (size φ s) * magnitude q (size ψ t))^r := by
  rw [mul_comm (magnitude p _)]
  refine cost hr hy (mul_nonneg (magnitude_nn _ (size_nn _ _))
    (magnitude_nn _ (size_nn _ _))) (size_nn _ _) fun j => ?_
  refine le_trans ?_ (cut_bound hq hp hp' (by rw [he,add_comm]) (size_nn _ _) hy hx hs j
    (column (side x y) j) fun _ h => le_of_not_ge h)
  unfold size colFun
  rw [mul_right_comm ‖ψ j‖]
  exact mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)

end CondensedAnalytic.LiquidTheory.ProductIdeal
