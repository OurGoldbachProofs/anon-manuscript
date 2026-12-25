import AlgebraicLifting.Intersection.PickPerimeter
import Mathlib.Analysis.Convex.Measure

/-! # Pick's theorem for a finite convex lattice hull -/

noncomputable section
namespace AlgebraicLifting.Intersection.Edge.Polygon
open MeasureTheory Set Pick
open scoped Pointwise

theorem open_columns (P : Polygon) (hn : (interior P.body).Nonempty) :
    (inside P.body : ℝ) = ∑ i ∈ Finset.Ioo P.xmin P.xmax,
      ((⌈P.flip.roof i⌉ : ℝ) + ⌈P.roof i⌉ - 1) := by
  rw [count_open (P := P.body) (compact_hull _) (convex_hull _) hn P.proj, ← P.body_flip]
  rfl

theorem horizontal_width_pos (P : Polygon) (hn : (interior P.body).Nonempty) :
    P.xmin < P.xmax := by
  obtain ⟨⟨x,y⟩,h⟩ := hn
  have hh := proj_interior P.proj h
  exact Int.cast_lt.mp (hh.1.trans hh.2)

theorem roof_sum (P : Polygon) (h : P.xmin < P.xmax) :
    (∑ i ∈ Finset.Ioo P.xmin P.xmax, rounded (P.roof i)) =
      2*P.upperArea - P.roof P.xmax - P.roof P.xmin :=
  upper_sum_open _ h P.integral_xmin P.integral_xmax

theorem pick_sum (P : Polygon) (hn : (interior P.body).Nonempty) :
    (count P.body : ℝ) + inside P.body = 2 * volume.real P.body + 2 := by
  have h := P.horizontal_width_pos hn
  have h' := P.flip.roof_sum (by rw [P.flip_extrema.1, P.flip_extrema.2]; exact h)
  rw [P.flip_extrema.1,P.flip_extrema.2] at h'
  have h₁ := P.flip.floor_xmin
  have h₂ := P.flip.floor_xmax
  rw [P.flip_extrema.1] at h₁
  rw [P.flip_extrema.2] at h₂
  rw [P.closed_columns, P.open_columns hn,
    ← Finset.insert_left_Ioc h.le, Finset.sum_insert (by simp),
    ← Finset.insert_right_Ioo h, Finset.sum_insert (by simp),
    h₁, h₂, P.floor_xmin, P.floor_xmax, add_assoc]
  conv_lhs => rhs; rw [add_assoc, ← Finset.sum_add_distrib]
  have e (i : ℤ) :
      (⌊P.flip.roof i⌋ : ℝ) + ⌊P.roof i⌋ + 1 + (⌈P.flip.roof i⌉ + (⌈P.roof i⌉ : ℝ) - 1) =
        rounded (P.flip.roof i) + rounded (P.roof i) := by
    unfold rounded
    ring
  simp only [e]
  rw [Finset.sum_add_distrib, h', P.roof_sum h, P.area]
  ring

theorem count_partition (P : Polygon) : count P.body = inside P.body + boundary P.body :=
  count_decompose (compact_hull _) P.finite_lattice

theorem perimeter_eq_boundary (P : Polygon) (hn : (interior P.body).Nonempty) :
    P.perimeter = (boundary P.body : ℝ) := by
  have h := congrArg (Nat.cast : ℕ → ℝ) P.count_partition
  rw [Nat.cast_add] at h
  linarith only [P.pick_sum hn, P.pick_closed, h]

theorem pick (P : Polygon) (hn : (interior P.body).Nonempty) :
    2 * volume.real P.body = 2 * (inside P.body : ℝ) + boundary P.body - 2 := by
  have h := congrArg (Nat.cast : ℕ → ℝ) P.count_partition
  rw [Nat.cast_add] at h
  linarith only [P.pick_sum hn,h]

theorem mixedArea_lattice (P Q : Polygon) :
    P.mixedArea Q = (count (P.body + Q.body) : ℝ) - count P.body - count Q.body + 1 := by
  have h := (P+Q).pick_closed
  rw [body_add,perimeter_add] at h
  unfold mixedArea
  linarith only [h,P.pick_closed,Q.pick_closed]

theorem mixedArea_inside (P Q : Polygon)
    (hp : (interior P.body).Nonempty) (hq : (interior Q.body).Nonempty) :
    P.mixedArea Q = (inside (P.body + Q.body) : ℝ) - inside P.body - inside Q.body + 1 := by
  have hs : (interior (P.body + Q.body)).Nonempty :=
    (hp.add hq).mono (subset_interior_iff_isOpen.mpr isOpen_interior.add_right |>.trans
      (interior_mono (add_subset_add interior_subset interior_subset)))
  have h := (P+Q).pick_sum (by rwa [body_add])
  rw [body_add] at h
  have hm := P.mixedArea_lattice Q
  unfold mixedArea at hm ⊢
  linarith only [h,P.pick_sum hp,Q.pick_sum hq,hm]

theorem area_of_empty_interior (P : Polygon) (h : interior P.body = ∅) :
    volume.real P.body = 0 := by
  have e : frontier P.body = P.body := by
    rw [frontier, (show IsClosed P.body from (compact_hull _).isClosed).closure_eq,
      h, sdiff_empty]
  have hz : volume (frontier P.body) = 0 := by
    rw [Measure.volume_eq_prod]; exact (convex_hull _).addHaar_frontier _
  rw [e] at hz
  rw [Measure.real,hz,ENNReal.toReal_zero]

open scoped Classical in
/-- The dimension-corrected interior count is one at a point, minus
the number of relative interior lattice points on a proper segment,
and the ordinary interior count in full dimension. -/
def signedInside (P : Polygon) : ℝ :=
  if (interior P.body).Nonempty then (inside P.body : ℝ) else 2 - count P.body

theorem signedInside_eq (P : Polygon) :
    P.signedInside = 2 * volume.real P.body + 2 - count P.body := by
  unfold signedInside
  split
  · next h => linarith only [P.pick_sum h]
  · next h => rw [P.area_of_empty_interior (not_nonempty_iff_eq_empty.mp h)]; ring

theorem mixedArea_signed (P Q : Polygon) :
    P.mixedArea Q = (P+Q).signedInside - P.signedInside - Q.signedInside + 1 := by
  rw [signedInside_eq,signedInside_eq,signedInside_eq,body_add]
  have hm := P.mixedArea_lattice Q
  unfold mixedArea at hm ⊢
  linarith only [hm]

end AlgebraicLifting.Intersection.Edge.Polygon

namespace AlgebraicLifting.Intersection.Pick
open MeasureTheory Edge

/-- Pick's theorem in the plane, allowing redundant generators. -/
theorem pick_theorem (V : Finset (ℤ × ℤ)) (hV : V.Nonempty)
    (h : (interior (latticeHull V)).Nonempty) :
    2 * volume.real (latticeHull V) =
      2 * (inside (latticeHull V) : ℝ) + boundary (latticeHull V) - 2 :=
  Polygon.pick ⟨V,hV⟩ h

end AlgebraicLifting.Intersection.Pick
