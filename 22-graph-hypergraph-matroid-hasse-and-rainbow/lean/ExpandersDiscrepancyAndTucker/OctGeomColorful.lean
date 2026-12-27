module
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

/-! A nearest-point proof of Bárány's colorful Carathéodory theorem. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExpandersDiscrepancyAndTucker.Oct
open Finset Module

open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The nearest point to zero defines a supporting half-space. -/
theorem closest_support {S : Set E} {p : E} (hc : Convex ℝ S) (hp : p ∈ S)
    (hm : ∀ x ∈ S, ‖p‖ ≤ ‖x‖) (x : E) (hx : x ∈ S) : ⟪p, p⟫ ≤ ⟪p, x⟫ := by
  let : Nonempty S := ⟨⟨p, hp⟩⟩
  have he : ‖(0 : E) - p‖ = ⨅ w : S, ‖(0 : E) - w.val‖ := by
    symm
    refine ciInf_eq_of_forall_ge_of_forall_gt_exists_lt ?_ ?_
    · intro w
      simpa using hm w.val w.property
    · exact fun _ h => ⟨⟨p, hp⟩, h⟩
  have h := (norm_eq_iInf_iff_real_inner_le_zero hc hp).mp he x hx
  simpa [inner_neg_left, inner_sub_right, sub_nonneg] using h

/-- If a nearest point is nonzero, its minimal convex representation uses
linearly independent points. The supporting hyperplane misses zero. -/
theorem closest_independent {ι : Type} [Fintype ι] {p : E} (hp : p ≠ 0)
    (z : ι → E) (w : ι → ℝ) (ha : AffineIndependent ℝ z)
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) (hm : ∑ i, w i • z i = p)
    (hb : ∀ i, ⟪p, p⟫ ≤ ⟪p, z i⟫) : LinearIndependent ℝ z := by
  have he : ∀ i, ⟪p, z i⟫ = ⟪p, p⟫ := by
    have eq : (∑ i, w i * ⟪p, p⟫) = ∑ i, w i * ⟪p, z i⟫ := by
      rw [← sum_mul, hs, one_mul]
      simp_rw [← real_inner_smul_right, ← inner_sum, hm]
    have le : ∀ i ∈ (univ : Finset ι), w i * ⟪p, p⟫ ≤ w i * ⟪p, z i⟫ :=
      fun i _ => mul_le_mul_of_nonneg_left (hb i) (hw i).le
    exact fun i => mul_left_cancel₀ (hw i).ne' ((sum_eq_sum_iff_of_le le).mp eq i
      (mem_univ i)).symm
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hsum := congrArg (inner ℝ p) hg
  simp only [inner_sum, real_inner_smul_right, he, ← sum_mul, inner_zero_right] at hsum
  have h0 := (mul_eq_zero.mp hsum).resolve_right (real_inner_self_pos.mpr hp).ne'
  exact ha.eq_zero_of_sum_eq_zero h0 hg i (mem_univ _)

variable {ι : Type} [Fintype ι] [FiniteDimensional ℝ E]

/-- A nonzero nearest point of a colorful hull survives deletion of some color. -/
theorem drop_color (hn : finrank ℝ E < Fintype.card ι)
    (f : ι → E) {p : E} (hp : p ∈ convexHull ℝ (Set.range f)) (h0 : p ≠ 0)
    (hm : ∀ x ∈ convexHull ℝ (Set.range f), ‖p‖ ≤ ‖x‖) :
    ∃ i, ∀ g : ι → E, (∀ j, j ≠ i → g j = f j) → p ∈ convexHull ℝ (Set.range g) := by
  obtain ⟨κ, inst, z, w, hz, ha, hw, hs, he⟩ := eq_pos_convex_span_of_mem_convexHull hp
  have hb : ∀ k, ⟪p, p⟫ ≤ ⟪p, z k⟫ := fun k =>
    closest_support (convex_convexHull _ _) hp hm _ (subset_convexHull _ _ (hz ⟨k, rfl⟩))
  have hcard := (closest_independent h0 z w ha hw hs he hb).fintype_card_le_finrank
  have hz' : ∀ k, ∃ i, f i = z k := fun k => hz ⟨k, rfl⟩
  choose r hr using hz'
  have hns : ¬Function.Surjective r :=
    fun h => (not_le.mpr hn) ((Fintype.card_le_of_surjective r h).trans hcard)
  unfold Function.Surjective at hns
  push Not at hns
  obtain ⟨i, hi⟩ := hns
  refine ⟨i, fun g hg => ?_⟩
  rw [← he]
  refine (convex_convexHull ℝ _).sum_mem (fun k _ => (hw k).le) hs ?_
  intro k _
  exact subset_convexHull _ _ ⟨r k, (hg _ (hi k)).trans (hr k)⟩


/-- One representative from each color suffices whenever there are more colors
than dimensions. The colors need not be disjoint. -/
theorem colorful_caratheodory (C : ι → Finset E) (hn : finrank ℝ E < Fintype.card ι)
    (hC : ∀ i, (0 : E) ∈ convexHull ℝ (C i : Set E)) :
    ∃ f : ι → E, (∀ i, f i ∈ C i) ∧ (0 : E) ∈ convexHull ℝ (Set.range f) := by
  classical
  let H := fun u : ∀ i, C i => convexHull ℝ (Set.range (fun i => (u i).val))
  let U := ⋃ u, H u
  have huc : IsCompact U := isCompact_iUnion fun u =>
    (Set.finite_range (fun i => (u i).val)).isCompact_convexHull ℝ
  have hun : U.Nonempty := by
    have hnC : ∀ i, (C i : Set E).Nonempty := fun i => convexHull_nonempty_iff.mp ⟨0, hC i⟩
    choose a ha using hnC
    let u : ∀ i, C i := fun i => ⟨a i, ha i⟩
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp ((Nat.zero_le _).trans_lt hn)
    exact ⟨a i, Set.mem_iUnion.mpr ⟨u, subset_convexHull _ _ ⟨i, rfl⟩⟩⟩
  obtain ⟨p, hp, hmin⟩ := huc.exists_isMinOn hun continuous_norm.continuousOn
  obtain ⟨u, hu⟩ := Set.mem_iUnion.mp hp
  let f : ι → E := fun i => (u i).val
  refine ⟨f, fun i => (u i).property, ?_⟩
  suffices p = 0 by rwa [← this]
  by_contra hne
  have hm : ∀ x ∈ H u, ‖p‖ ≤ ‖x‖ := fun _ hx => hmin (Set.mem_iUnion.mpr ⟨u, hx⟩)
  obtain ⟨i, hi⟩ := drop_color hn f hu hne hm
  have hsub : (C i : Set E) ⊆ {x | ⟪p, p⟫ ≤ ⟪p, x⟫} := by
    intro x hx
    let v := Function.update u i (⟨x, hx⟩ : C i)
    let g : ι → E := fun j => (v j).val
    have hv : p ∈ H v := hi g (by
      intro j hj
      simp [g, v, hj, f, Function.update_of_ne])
    have hm' : ∀ y ∈ H v, ‖p‖ ≤ ‖y‖ := fun _ hy => hmin (Set.mem_iUnion.mpr ⟨v, hy⟩)
    exact closest_support (convex_convexHull _ _) hv hm' x
      (subset_convexHull _ _ ⟨i, by simp [v]⟩)
  have hlin : IsLinearMap ℝ (fun x => ⟪p, x⟫) :=
    ⟨fun _ _ => inner_add_right _ _ _, fun _ _ => real_inner_smul_right _ _ _⟩
  have ht : ⟪p, p⟫ ≤ ⟪p, (0 : E)⟫ :=
    convexHull_min hsub (convex_halfSpace_ge hlin _) (hC i)
  rw [inner_zero_right] at ht
  exact (real_inner_self_pos.mpr hne).not_ge ht

end ExpandersDiscrepancyAndTucker.Oct
