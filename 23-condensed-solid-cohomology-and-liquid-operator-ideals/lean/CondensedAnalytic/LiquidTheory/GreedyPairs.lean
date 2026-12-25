import CondensedAnalytic.LiquidTheory.ApproxNumbers
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-! Greedy orthonormal pairs without a countable basis, eigenvalue
enumeration or compactness assumption. -/
noncomputable section
open Module Submodule InnerProductSpace Finset
open scoped RealInnerProductSpace
namespace CondensedAnalytic.LiquidTheory.Approx
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {T : E →L[ℝ] F} {n : ℕ} {t : ℝ}

def unitized (x : E) := ‖x‖⁻¹ • x

lemma unitized_norm {x : E} (h : x ≠ 0) : ‖unitized x‖ = 1 := by
  rw [unitized, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

lemma unitized_scale {x : E} (h : x ≠ 0) : ‖x‖ • unitized x = x := by
  rw [unitized,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr h),one_smul]

lemma unitized_mem {V : Submodule ℝ E} {x : E} (h : x ∈ V) : unitized x ∈ V :=
  V.smul_mem _ h

lemma project_low (V : Submodule ℝ F) [FiniteDimensional ℝ V] (hV : finrank ℝ V ≤ n) :
    Low V.starProjection n := by
  change Module.rank ℝ V.starProjection.toLinearMap.range ≤ _
  rw [range_starProjection, ← Module.finrank_eq_rank]
  exact Nat.cast_le.mpr hV

lemma get_unit (ht : 0 ≤ t) (h : t < ‖T‖) : ∃ z, ‖z‖ = 1 ∧ t < ‖T z‖ := by
  by_contra! hh
  exact h.not_ge (ContinuousLinearMap.opNorm_le_of_unit_norm ht hh)

lemma step_input (U : Submodule ℝ E) [FiniteDimensional ℝ U]
    (V : Submodule ℝ F) [FiniteDimensional ℝ V] (hV : finrank ℝ V ≤ n)
    (hT : ∀ x ∈ U, T x ∈ V) (ht : 0 ≤ t) (h : t < an T n) :
    ∃ z ∈ Uᗮ, ‖z‖ = 1 ∧ t < ‖T z - V.starProjection (T z)‖ := by
  let D := T - V.starProjection.comp T
  obtain ⟨x,hx,hx'⟩ := get_unit ht (h.trans_le (an_le _ ((project_low V hV).pre T)))
  let w := x - U.starProjection x
  have he : D w = D x := by
    have h₀ : D (U.starProjection x) = 0 := sub_eq_zero.mpr
      (V.starProjection_eq_self_iff.mpr (hT _ (U.orthogonalProjectionOnto x).2)).symm
    rw [show w = x - U.starProjection x from rfl,map_sub,h₀,sub_zero]
  have hn : ‖w‖ ≤ 1 := by
    unfold w
    rw [← starProjection_orthogonal_val]
    exact (Uᗮ.norm_starProjection_apply_le x).trans hx.le
  have hw : w ≠ 0 := by
    intro h₀
    rw [h₀,map_zero] at he
    exact (norm_pos_iff.mp (ht.trans_lt hx')) he.symm
  refine ⟨unitized w,unitized_mem (U.sub_starProjection_mem_orthogonal x),
    unitized_norm hw,?_⟩
  change t < ‖D (unitized w)‖
  refine hx'.trans_le ?_
  change ‖D x‖ ≤ _
  rw [← he, ← unitized_scale hw, map_smul, norm_smul,Real.norm_eq_abs,abs_norm]
  rw [unitized_scale hw]
  exact mul_le_of_le_one_left (norm_nonneg _) hn

lemma step_output (V : Submodule ℝ F) [FiniteDimensional ℝ V] {v : F}
    (ht : 0 ≤ t) (h : t < ‖v - V.starProjection v‖) :
    ∃ w ∈ Vᗮ, ‖w‖ = 1 ∧ t < ⟪w,v⟫ ∧ ∀ W : Submodule ℝ F, V ≤ W → w ∈ W → v ∈ W := by
  let z := v - V.starProjection v
  have hz := norm_pos_iff.mp (ht.trans_lt h)
  have hu : unitized z ∈ Vᗮ := unitized_mem (V.sub_starProjection_mem_orthogonal v)
  have hv : V.starProjection v ∈ V := (V.orthogonalProjectionOnto v).2
  refine ⟨unitized z,hu,unitized_norm hz,?_,?_⟩
  · have he : ⟪unitized z,z⟫ = ⟪unitized z,v⟫ := by
      rw [show z = v - V.starProjection v from rfl,inner_sub_right,
        (V.mem_orthogonal' _).mp hu _ hv,sub_zero]
    rw [← he,unitized,real_inner_smul_left,real_inner_self_eq_norm_sq,
      sq,← mul_assoc,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz),one_mul]
    exact h
  · intro W hv' hu'
    have hw := W.smul_mem ‖z‖ hu'
    rw [unitized_scale hz] at hw
    exact (sub_add_cancel v (V.starProjection v)) ▸ W.add_mem hw (hv' hv)

theorem frames (T : E →L[ℝ] F) (r : ℕ → ℝ) (hr : ∀ i, 0 ≤ r i) (n : ℕ)
    (h : ∀ i < n, r i < an T i) :
    ∃ (u : Fin n → E) (v : Fin n → F), Orthonormal ℝ u ∧ Orthonormal ℝ v ∧
      (∀ i, T (u i) ∈ span ℝ (Set.range v)) ∧
      ∑ i ∈ range n, r i ≤ ∑ i, ⟪v i,T (u i)⟫ := by
  induction n with
  | zero =>
    exact ⟨0,0,Orthonormal.of_isEmpty _,Orthonormal.of_isEmpty _,
      fun i => Fin.elim0 i,by simp⟩
  | succ n ih =>
    obtain ⟨u,v,hu,hv,hm,hp⟩ := ih fun i hi => h _ (hi.trans n.lt_succ_self)
    let U := span ℝ (Set.range u)
    let V := span ℝ (Set.range v)
    have : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite ℝ (Set.finite_range u)
    have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
    have hV : finrank ℝ V ≤ n :=
      (finrank_range_le_card (R := ℝ) v).trans (Fintype.card_fin n).le
    have hmap : U ≤ V.comap T.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact hm i
    obtain ⟨z,hz,hn,hz'⟩ := step_input U V hV (T := T) (fun _ hx => hmap hx) (hr n)
      (h n n.lt_succ_self)
    obtain ⟨w,hw,hl,ht',hW⟩ := step_output V (hr n) hz'
    let W := span ℝ (Set.range (Matrix.vecCons w v))
    have hle : V ≤ W := by
      apply Submodule.span_mono
      rintro _ ⟨i,rfl⟩
      exact ⟨i.succ, Matrix.cons_val_succ _ _ _⟩
    refine ⟨Matrix.vecCons z u,Matrix.vecCons w v,orthonormal_vecCons_iff.mpr
      ⟨hn,fun i => (U.mem_orthogonal' _).mp hz _ (subset_span (Set.mem_range_self i)),hu⟩,
      orthonormal_vecCons_iff.mpr
      ⟨hl,fun i => (V.mem_orthogonal' _).mp hw _ (subset_span (Set.mem_range_self i)),hv⟩,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hW W hle (subset_span ⟨0,rfl⟩)
      | succ i => exact hle (hm i)
    · rw [sum_range_succ, Fin.sum_univ_succ, add_comm]
      exact add_le_add ht'.le hp

end CondensedAnalytic.LiquidTheory.Approx
