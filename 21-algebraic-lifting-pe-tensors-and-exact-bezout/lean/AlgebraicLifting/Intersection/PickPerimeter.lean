import AlgebraicLifting.Intersection.PickColumns
import AlgebraicLifting.Intersection.PickSums
import AlgebraicLifting.Intersection.EdgeLength

/-! # The directed lattice perimeter and the closed form of Pick's formula

The half-open convention gives each upper edge its right endpoint.
A vertical segment contributes its full length at each extremum.
-/

noncomputable section
namespace AlgebraicLifting.Intersection.Edge.Polygon
open MeasureTheory Set Pick
open scoped Pointwise

/-- The two chains and the two vertical faces, with repeated directions
counted separately when the hull is a segment. -/
def perimeter (P : Polygon) : ℝ :=
  P.upperLength + P.flip.upperLength + P.height P.xmax + P.height P.xmin

theorem perimeter_edges (P : Polygon) :
    P.perimeter = (∑ s ∈ P.slopes, (P.length s : ℝ)) +
      (∑ s ∈ P.flip.slopes, (P.flip.length s : ℝ)) +
      P.height P.xmax + P.height P.xmin := by
  rw [perimeter, P.upperLength_eq (Finset.Subset.refl _),
    P.flip.upperLength_eq (Finset.Subset.refl _)]

theorem perimeter_add (P Q : Polygon) : (P+Q).perimeter = P.perimeter + Q.perimeter := by
  simp only [perimeter, height, roof_xmin_add, roof_xmax_add]
  simp only [← (P+Q).flip_extrema.1, ← (P+Q).flip_extrema.2]
  simp only [flip_add, upperLength_add, roof_xmin_add, roof_xmax_add,
    P.flip_extrema.1, P.flip_extrema.2, Q.flip_extrema.1, Q.flip_extrema.2]
  ring

theorem integral_xmin (P : Polygon) : integralHeight P.body P.xmin :=
  ⟨P.proj.ge (left_mem_Icc.mpr (Int.cast_le.mpr P.xmin_le_xmax)),
    _,P.left_height (P.slopes.max' P.slopes_ne)⟩

theorem integral_xmax (P : Polygon) : integralHeight P.body P.xmax :=
  ⟨P.proj.ge (right_mem_Icc.mpr (Int.cast_le.mpr P.xmin_le_xmax)),
    _,P.right_height (P.slopes.min' P.slopes_ne)⟩

theorem floor_xmin (P : Polygon) : (⌊P.roof P.xmin⌋ : ℝ) = P.roof P.xmin := by
  obtain ⟨z,hz⟩ := P.integral_xmin.2
  rw [roof,hz,Int.floor_intCast]

theorem floor_xmax (P : Polygon) : (⌊P.roof P.xmax⌋ : ℝ) = P.roof P.xmax := by
  obtain ⟨z,hz⟩ := P.integral_xmax.2
  rw [roof,hz,Int.floor_intCast]

open scoped Classical in
theorem floor_relation (u : ℝ) :
    2 * (⌊u⌋ : ℝ) = rounded u + (if ∃ z : ℤ, u = z then (1 : ℝ) else 0) - 1 := by
  split
  · next h =>
      obtain ⟨z,rfl⟩ := h
      rw [rounded_int, Int.floor_intCast]
      ring
  · next h =>
      have he : ⌈u⌉ = ⌊u⌋ + 1 := by
        apply Int.ceil_eq_iff.mpr
        push_cast
        rw [add_sub_cancel_right]
        exact ⟨lt_of_le_of_ne (Int.floor_le _) (fun he => h ⟨_,he.symm⟩),
          (Int.lt_floor_add_one _).le⟩
      rw [rounded, he, Int.cast_add, Int.cast_one]
      ring

/-- Exact sum of floors of the roof. -/
theorem floor_sum (P : Polygon) :
    2 * (∑ i ∈ Finset.Icc P.xmin P.xmax, (⌊P.roof i⌋ : ℝ)) =
      2*P.upperArea + P.roof P.xmin + P.roof P.xmax + P.upperLength -
        ((Finset.Ioc P.xmin P.xmax).card : ℝ) := by
  have h : (∑ i ∈ Finset.Ioc P.xmin P.xmax, rounded (P.roof i)) =
      2*P.upperArea + P.roof P.xmax - P.roof P.xmin :=
    upper_sum _ P.xmin_le_xmax P.integral_xmin P.integral_xmax
  rw [← Finset.insert_left_Ioc P.xmin_le_xmax, Finset.sum_insert (by simp),
    P.floor_xmin, mul_add, Finset.mul_sum]
  simp only [floor_relation, Finset.sum_sub_distrib, Finset.sum_add_distrib, h,
    Finset.sum_const, nsmul_eq_mul, mul_one, upperLength]
  ring

theorem finite_lattice (P : Polygon) : (lattice P.body).Finite := by
  rw [lattice_columns (P := P.body) (compact_hull _) (convex_hull _) P.proj]
  exact Finset.finite_toSet _

theorem closed_columns (P : Polygon) : (count P.body : ℝ) =
    ∑ i ∈ Finset.Icc P.xmin P.xmax, ((⌊P.flip.roof i⌋ : ℝ) + ⌊P.roof i⌋ + 1) := by
  rw [count_closed (P := P.body) (compact_hull _) (convex_hull _) P.proj, ← P.body_flip]
  rfl

/-- The area formula valid for all dimensions. -/
theorem pick_closed (P : Polygon) :
    2 * (count P.body : ℝ) = 2 * volume.real P.body + P.perimeter + 2 := by
  have h := P.flip.floor_sum
  rw [P.flip_extrema.1,P.flip_extrema.2] at h
  rw [P.closed_columns, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul, mul_one, P.area, perimeter, height, height]
  have e : (Finset.Icc P.xmin P.xmax).card = (Finset.Ioc P.xmin P.xmax).card + 1 := by
    rw [← Finset.insert_left_Ioc P.xmin_le_xmax, Finset.card_insert_of_notMem (by simp)]
  rw [e,Nat.cast_add,Nat.cast_one]
  linarith only [P.floor_sum,h]

end AlgebraicLifting.Intersection.Edge.Polygon
