import CondensedAnalytic.LiquidTheory.Schatten
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-! Attainment for a compact map on a real Hilbert space. Maximize the
norm over the *closure* of the image of the unit ball. Riesz representation
of a single functional produces an actual unit preimage. -/
noncomputable section
open Module Submodule InnerProductSpace Finset
open scoped RealInnerProductSpace
namespace CondensedAnalytic.LiquidTheory.Approx
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {T : E →L[ℝ] F} {n : ℕ} {t : ℝ}
open Filter
open scoped Topology
variable [CompleteSpace E]

omit [CompleteSpace E] in
lemma max_image (h : IsCompactOperator T) :
    ∃ y ∈ closure (T '' Metric.closedBall 0 1), ‖y‖ = ‖T‖ := by
  have hc := h.isCompact_closure_image_closedBall 1
  have hz : T 0 ∈ closure (T '' Metric.closedBall 0 1) :=
    subset_closure ⟨0,by simp,rfl⟩
  obtain ⟨y,hy,hmax⟩ := hc.exists_isMaxOn ⟨_,hz⟩ continuous_norm.continuousOn
  refine ⟨y,hy,le_antisymm ?_ (ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _) ?_)⟩
  · have hs : closure (T '' Metric.closedBall 0 1) ⊆ {z | ‖z‖ ≤ ‖T‖} := by
      apply closure_minimal _ (isClosed_le continuous_norm continuous_const)
      rintro _ ⟨x,hx,rfl⟩
      exact (T.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg _) (by simpa using hx))
    exact hs hy
  · intro x hx
    exact hmax (subset_closure ⟨x,by simp [hx],rfl⟩)

omit [CompleteSpace E] in
lemma witness_norm {y : F} (hy : y ∈ closure (T '' Metric.closedBall 0 1))
    (he : ‖y‖ = ‖T‖) {u : E} (hu : ∀ x, ⟪u,x⟫ = ⟪y,T x⟫) :
    ‖u‖ = ‖T‖ ^ 2 := by
  have hs : closure (T '' Metric.closedBall 0 1) ⊆ {z | ⟪y,z⟫ ≤ ‖u‖} := by
    apply closure_minimal _ (isClosed_le (continuous_const.inner continuous_id) continuous_const)
    rintro _ ⟨x,hx,rfl⟩
    change ⟪y,T x⟫ ≤ ‖u‖
    rw [← hu]
    exact (le_abs_self _).trans ((norm_inner_le_norm (𝕜 := ℝ) u x).trans
      (mul_le_of_le_one_right (norm_nonneg _) (by simpa using hx)))
  have hl : ⟪y,y⟫ ≤ ‖u‖ := hs hy
  rw [real_inner_self_eq_norm_sq, he] at hl
  have ht : ‖u‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖u‖ := by
    rw [← real_inner_self_eq_norm_sq, hu]
    refine (le_abs_self _).trans ((norm_inner_le_norm (𝕜 := ℝ) _ _).trans ?_)
    rw [he, sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
  exact le_antisymm (by nlinarith [sq_nonneg (‖u‖ - ‖T‖ ^ 2),sq_nonneg ‖T‖]) hl

structure Top (T : E →L[ℝ] F) (x : E) : Prop where
  norm : T ≠ 0 → ‖x‖ = 1
  image : ‖T x‖ = ‖T‖
  equation : ∀ z, ⟪T x,T z⟫ = ‖T‖ ^ 2 * ⟪x,z⟫

theorem top_exists (h : IsCompactOperator T) : ∃ x : E, Top T x := by
  by_cases ht : T = 0
  · subst T
    exact ⟨0,by constructor <;> simp⟩
  obtain ⟨y,hy,he⟩ := max_image h
  obtain ⟨u,hu⟩ := (toDual ℝ E).surjective ((innerSL ℝ y).comp T)
  have h₀ (x : E) : ⟪u,x⟫ = ⟪y,T x⟫ := DFunLike.congr_fun hu x
  have hn := witness_norm hy he h₀
  have hp : u ≠ 0 := norm_pos_iff.mp (hn.symm ▸ sq_pos_of_ne_zero (norm_ne_zero_iff.mpr ht))
  let x := unitized u
  have hx : ‖x‖ = 1 := unitized_norm hp
  have hid (z : E) : ⟪y,T z⟫ = ‖T‖ ^ 2 * ⟪x,z⟫ := by
    rw [← h₀, ← hn, ← real_inner_smul_left,unitized_scale hp]
  have hye : y = T x := by
    have hle : ‖T x‖ ≤ ‖T‖ := (T.le_opNorm x).trans (by rw [hx,mul_one])
    rw [← sub_eq_zero,← norm_eq_zero]
    have hk := norm_sub_sq_real y (T x)
    rw [he,hid,real_inner_self_eq_norm_sq,hx] at hk
    nlinarith [sq_le_sq₀ (norm_nonneg (T x)) (norm_nonneg T) |>.mpr hle]
  exact ⟨x,fun _ => hx,hye ▸ he,fun z => by rw [← hye]; exact hid z⟩

end CondensedAnalytic.LiquidTheory.Approx
