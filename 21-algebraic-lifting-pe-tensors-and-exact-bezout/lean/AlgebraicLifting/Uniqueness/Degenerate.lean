import AlgebraicLifting.Uniqueness.Width

/-! Sharp isoperimetric equality, including lower-dimensional compact
convex sets under the right-variation definition of surface area. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Uniqueness
open MeasureTheory Filter Topology Finset MixedVolume AlgebraicLifting.Convex LogConcave
open scoped Pointwise
namespace Flat
open Fan Module
variable {n : ℕ} {P Q : Set (V n)}

theorem round_positive (h : Round P) (hu : 0 < volume.real (unitBall (Fin (n+1)))) :
    0 < volume.real P := by
  obtain ⟨r,hr,z,rfl⟩ := h
  rw [translate_volume,volume_dilate _ hr.le]
  positivity

theorem positive_span (p : Body P) (hp : 0 < volume.real P) :
    finrank ℝ (vectorSpan ℝ P) = n+1 := by
  have he : vectorSpan ℝ P = ⊤ := by
    by_contra h
    exact hp.ne' ((volume_iff_span p).mpr h)
  rw [he,finrank_top,finrank_pi,Fintype.card_fin]

end Flat
open Flat Module

theorem isoperimetric_plane_all {A : Set (Fin 2 → ℝ)} (p : Body A) :
    4 * Real.pi * volume.real A = surface A ^ 2 ↔
      Round A ∨ finrank ℝ (vectorSpan ℝ A) < 1 := by
  rcases measureReal_nonneg (μ := volume) (s := A) |>.eq_or_lt with h|h
  · have hn : ¬Round A := fun u => (round_positive u (by rw [disk_area]; exact Real.pi_pos)).ne h
    rw [or_iff_right hn,← surface_zero_iff p h.symm,← h,mul_zero,eq_comm,sq_eq_zero_iff]
  rw [isoperimetric_plane_iff p h,positive_span p h,or_iff_left (by decide)]

theorem isoperimetric_space_all {A : Set (Fin 3 → ℝ)} (p : Body A) :
    36 * Real.pi * volume.real A ^ 2 = surface A ^ 3 ↔
      Round A ∨ finrank ℝ (vectorSpan ℝ A) < 2 := by
  rcases measureReal_nonneg (μ := volume) (s := A) |>.eq_or_lt with h|h
  · have hn : ¬Round A := fun u => (round_positive u (by rw [sphere_volume]; positivity)).ne h
    rw [or_iff_right hn,← surface_zero_iff p h.symm,← h,zero_pow (by decide : 2 ≠ 0),
      mul_zero,eq_comm,pow_eq_zero_iff (by decide : 3 ≠ 0)]
  rw [isoperimetric_space_iff p h,positive_span p h,or_iff_left (by decide)]

theorem segment_equality (v : Fin 3 → ℝ) :
    let A := segment ℝ (0 : Fin 3 → ℝ) v
    36 * Real.pi * volume.real A ^ 2 = surface A ^ 3 ∧ ¬Round A := by
  have hd : finrank ℝ (vectorSpan ℝ (segment ℝ 0 v)) < 2 := by
    have he := span_extrusion (P := (0 : Set (Fin 3 → ℝ))) Body.zero v
    rw [zero_add,show (0 : Set (Fin 3 → ℝ)) = {0} from rfl,vectorSpan_singleton,sup_eq_right.mpr bot_le] at he
    rw [he]
    exact lt_of_le_of_lt (finrank_span_le_ncard _ (Set.finite_singleton v)) (by simp)
  refine ⟨(isoperimetric_space_all (Body.segment v)).mpr (.inr hd),fun h => ?_⟩
  rw [positive_span (Body.segment v) (round_positive h (by rw [sphere_volume]; positivity))] at hd
  exact (by decide : ¬3 < 2) hd

end AlgebraicLifting.Uniqueness
