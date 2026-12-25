import AlgebraicLifting.Intersection.EdgeNormal
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Mixed-area formula and nonnegativity -/

noncomputable section
namespace AlgebraicLifting.Intersection.Edge
open scoped Pointwise
open Set MeasureTheory

namespace Polygon

theorem cast_riseR_abs (P : Polygon) : (P.riseR.natAbs : ℝ) = P.height P.xmax := by
  rw [← Int.cast_natCast, Int.natAbs_of_nonneg P.riseR_nonneg, P.cast_riseR]

theorem cast_riseL_abs (P : Polygon) : (P.riseL.natAbs : ℝ) = P.height P.xmin := by
  rw [← Int.cast_natCast, Int.natAbs_of_nonneg P.riseL_nonneg, P.cast_riseL]

theorem sum_edgeLength (P : Polygon) :
    (∑ e ∈ P.edges, (P.edgeLength e : ℝ)) =
      P.upperLength + P.flip.upperLength + P.height P.xmax + P.height P.xmin := by
  rw [edges, Finset.sum_filter_of_ne (by
    intro e _ he; exact Nat.pos_of_ne_zero (fun h => he (by rw [h, Nat.cast_zero]))),
    fan, Finset.sum_disjSum, Finset.sum_disjSum, Fintype.sum_bool,
    P.upperLength_eq (Finset.Subset.refl _), P.flip.upperLength_eq (Finset.Subset.refl _)]
  simp only [edgeLength, cast_riseR_abs, cast_riseL_abs, add_assoc]

/-- Mixed area in the normalization of the area difference. -/
theorem mixedArea_edges (P Q : Polygon) :
    P.mixedArea Q = ∑ e ∈ P.edges, Q.h (P.normal e) * P.edgeLength e := by
  rw [edges, Finset.sum_filter_of_ne (by
    intro e _ he; exact Nat.pos_of_ne_zero (fun h => he (by rw [h, Nat.cast_zero, mul_zero]))),
    fan, Finset.sum_disjSum, Finset.sum_disjSum, Fintype.sum_bool, mixedArea_formula]
  have hu (R T : Polygon) (s : ℝ) :
      T.h (-R.stepY s,R.stepX s) * R.length s = R.dx s * T.support s := by
    rw [mul_comm, h_top_mul]
  simp only [edgeLength, normal, h_right, h_left, hu, h_flip, cast_riseR_abs,
    cast_riseL_abs, upperSum]
  ring

/-- The area difference is zero when the second summand is a point. -/
theorem mixedArea_point (P Q : Polygon) {z : ℝ × ℝ} (hz : Q.body = {z}) :
    P.mixedArea Q = 0 := by
  let : NullSingletonClass (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]; infer_instance
  let : Measure.IsAddLeftInvariant (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]; infer_instance
  rw [mixedArea, hz, add_comm, singleton_add, image_add_left, Measure.real,
    measure_preimage_add, Measure.real, Measure.real, measure_singleton,
    ENNReal.toReal_zero, sub_self, sub_zero]

theorem mixedArea_nonneg (P Q : Polygon) : 0 ≤ P.mixedArea Q := by
  obtain ⟨z,hz⟩ := Q.ne
  let R : Polygon := ⟨{z}, Finset.singleton_nonempty z⟩
  have hr : R.body = {Pick.embed z} := by
    change Pick.latticeHull {z} = _
    rw [Pick.latticeHull, Finset.coe_singleton, image_singleton, convexHull_singleton]
  rw [← P.mixedArea_point R hr]
  exact P.mixedArea_mono_right (by rw [hr]; exact singleton_subset_iff.mpr (Pick.mem_hull hz))

end Polygon
end AlgebraicLifting.Intersection.Edge
