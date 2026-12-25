import CondensedAnalytic.LiquidTheory.TopSingular

/-! Successive norm-attaining rank-one terms. -/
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
open scoped Classical

def pivot (T : E →L[ℝ] F) : E :=
  if h : IsCompactOperator T then (top_exists h).choose else 0

lemma pivot_top (h : IsCompactOperator T) : Top T (pivot T) := by
  rw [pivot,dite_eq_left h]
  exact (top_exists h).choose_spec

def leading (T : E →L[ℝ] F) : E →L[ℝ] F := rankOne ℝ (T (pivot T)) (pivot T)

def peel (T : E →L[ℝ] F) := T - leading T

lemma peel_apply (T : E →L[ℝ] F) (z : E) :
    peel T z = T z - ⟪pivot T,z⟫ • T (pivot T) := rfl

lemma peel_compact (h : IsCompactOperator T) : IsCompactOperator (peel T) := by
  have hk : IsCompactOperator (innerSL ℝ (pivot T)) :=
    isCompactOperator_of_locallyCompactSpace_dom _
  have hc : Continuous fun r : ℝ => r • T (pivot T) := continuous_id.smul continuous_const
  exact h.sub (hk.continuous_comp hc)

lemma peel_kills (h : IsCompactOperator T) : peel T (pivot T) = 0 := by
  by_cases hz : T = 0
  · subst T
    simp [peel_apply]
  rw [peel_apply,real_inner_self_eq_norm_sq,(pivot_top h).norm hz,one_pow,one_smul,sub_self]

lemma peel_sq (h : IsCompactOperator T) (z : E) :
    ‖peel T z‖ ^ 2 = ‖T z‖ ^ 2 - ‖T‖ ^ 2 * ⟪pivot T,z⟫ ^ 2 := by
  rw [peel_apply,norm_sub_sq_real,real_inner_comm (⟪pivot T,z⟫ • T (pivot T)),
    real_inner_smul_left, (pivot_top h).equation, norm_smul, Real.norm_eq_abs,
    mul_pow,sq_abs,(pivot_top h).image]
  ring

theorem peel_bound (h : IsCompactOperator T) : ‖peel T‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  apply le_of_sq_le_sq _ (by positivity)
  rw [peel_sq h]
  exact (sub_le_self _ (by positivity)).trans
    (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) _)

theorem lift_bound (h : IsCompactOperator T) (ht : 0 < t) (hT : t ≤ ‖T‖)
    {z : E} (hz : t * ‖z‖ ≤ ‖peel T z‖) (a : ℝ) :
    t * ‖z + a • pivot T‖ ≤ ‖T (z + a • pivot T)‖ := by
  have hx := (pivot_top h).norm (norm_pos_iff.mp (ht.trans_le hT))
  have h₀ := pow_le_pow_left₀ (by positivity) hz 2
  rw [mul_pow,peel_sq h] at h₀
  have h₁ := mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ht.le hT 2))
    (sq_nonneg (a+⟪pivot T,z⟫))
  have h₂ := mul_nonneg (sq_nonneg t) (sq_nonneg ⟪pivot T,z⟫)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,map_add,map_smul,norm_add_sq_real,norm_add_sq_real,
    real_inner_comm (a • pivot T),real_inner_comm (a • T (pivot T)),
    real_inner_smul_left, real_inner_smul_left, (pivot_top h).equation,
    norm_smul,norm_smul,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,hx,(pivot_top h).image]
  linarith only [h₀,h₁,h₂]

end CondensedAnalytic.LiquidTheory.Approx
