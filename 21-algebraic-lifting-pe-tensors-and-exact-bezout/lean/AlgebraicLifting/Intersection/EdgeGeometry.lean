import AlgebraicLifting.Intersection.EdgeChords
import AlgebraicLifting.Intersection.PickTheorem

/-! # Directed geometric edges

The boundary orientation is counterclockwise. Rotating a displacement
clockwise gives the outward normal multiplied by its lattice length. -/

noncomputable section
namespace AlgebraicLifting.Intersection.Edge
open scoped Pointwise
open Set MeasureTheory

namespace Polygon

def reflect (z : ℤ × ℤ) := (z.1,-z.2)

def start (P : Polygon) : Direction → ℤ × ℤ
  | .inl (.inl s) => P.right s
  | .inl (.inr s) => reflect (P.flip.left s)
  | .inr true => (P.xmax,-P.flip.rightY)
  | .inr false => (P.xmin,P.leftY)

def finish (P : Polygon) : Direction → ℤ × ℤ
  | .inl (.inl s) => P.left s
  | .inl (.inr s) => reflect (P.flip.right s)
  | .inr true => (P.xmax,P.rightY)
  | .inr false => (P.xmin,-P.flip.leftY)

def displacement (P : Polygon) (e : Direction) := P.finish e - P.start e

theorem rotated (P : Polygon) (e : Direction) :
    ((P.displacement e).2,-(P.displacement e).1) =
      ((P.normal e).1 * (P.edgeLength e : ℤ), (P.normal e).2 * (P.edgeLength e : ℤ)) := by
  rcases e with (s|s)|(_|_) <;>
    simp only [displacement, start, finish, normal, edgeLength, reflect, Prod.fst_sub,
      Prod.snd_sub, neg_mul, P.scale_stepX, P.scale_stepY, P.flip.scale_stepX, P.flip.scale_stepY,
      Int.natAbs_of_nonneg P.riseL_nonneg, Int.natAbs_of_nonneg P.riseR_nonneg,
      dx, dy] <;> (try unfold riseR) <;> (try unfold riseL) <;> congr 1 <;> ring

theorem edgeLength_gcd (P : Polygon) (e : Direction) :
    P.edgeLength e = Int.gcd (P.displacement e).1 (P.displacement e).2 := by
  rcases e with (s|s)|(_|_)
  · simp only [edgeLength, length, dx, dy, displacement, start, finish,
      Prod.fst_sub, Prod.snd_sub]
    rw [← neg_sub (P.left s).1, ← neg_sub (P.left s).2]
    simp only [Int.gcd, Int.natAbs_neg]
  · simp only [edgeLength, length, dx, dy, displacement, start, finish, reflect,
      Prod.fst_sub, Prod.snd_sub, neg_sub_neg]
    rw [← neg_sub (P.flip.left s).2]
    simp only [Int.gcd, Int.natAbs_neg]
  · simp [edgeLength, displacement, start, finish, riseL]
    rw [show -P.flip.leftY-P.leftY = -(P.leftY + P.flip.leftY) by ring, Int.natAbs_neg]
  · simp [edgeLength, displacement, start, finish, riseR]

theorem perimeter_gcd (P : Polygon) :
    P.perimeter = ∑ e ∈ P.edges, (Int.gcd (P.displacement e).1 (P.displacement e).2 : ℝ) := by
  rw [perimeter, ← P.sum_edgeLength]
  simp only [edgeLength_gcd]

theorem edge_endpoints_ne (P : Polygon) {e : Direction} (he : e ∈ P.edges) :
    P.start e ≠ P.finish e := by
  intro h
  have h₁ := (Finset.mem_filter.mp he).2
  rw [edgeLength_gcd, displacement, h, sub_self] at h₁
  simp at h₁

theorem leftY_eq (P : Polygon) : (P.leftY : ℝ) = P.roof P.xmin :=
  (P.left_height _).symm

theorem rightY_eq (P : Polygon) : (P.rightY : ℝ) = P.roof P.xmax :=
  (P.right_height _).symm

/-- The geometric face is exactly the entire exposed chord. -/
theorem exposed_segment (P : Polygon) {e : Direction} (he : e ∈ P.edges) :
    P.exposed (P.normal e) =
      segment ℝ (Pick.embed (P.start e)) (Pick.embed (P.finish e)) := by
  have h := (Finset.mem_filter.mp he).2
  rcases e with (s|s)|(_|_)
  · rw [normal, P.exposed_top (P.length_ne h), upperFace_eq, start, finish, segment_symm]
  · rw [normal, exposed_flip, P.flip.exposed_top (P.flip.length_ne h), upperFace_eq]
    have hseg := image_segment ℝ Pick.mirror.toAffineMap
      (Pick.embed (P.flip.left s)) (Pick.embed (P.flip.right s))
    rw [LinearMap.coe_toAffineMap] at hseg
    rw [hseg]
    simp [start, finish, reflect, Pick.mirror_apply, Pick.embed]
  · have hx : (P.xmin : ℝ) ∈ Prod.fst '' P.body :=
      P.proj.ge (left_mem_Icc.mpr (Int.cast_le.mpr P.xmin_le_xmax))
    simp only [exposed, normal, h_left, pairing, Int.cast_neg, Int.cast_one,
      Int.cast_zero, neg_one_mul, zero_mul, add_zero, neg_inj]
    rw [P.exposed_vertical _ hx, segment_symm]
    simp only [start, finish, Pick.embed, Int.cast_neg, leftY_eq, P.flip_extrema.1]
  · have hx : (P.xmax : ℝ) ∈ Prod.fst '' P.body :=
      P.proj.ge (right_mem_Icc.mpr (Int.cast_le.mpr P.xmin_le_xmax))
    simp only [exposed, normal, h_right, pairing, Int.cast_one, Int.cast_zero, one_mul,
      zero_mul, add_zero]
    rw [P.exposed_vertical _ hx]
    simp only [start, finish, Pick.embed, Int.cast_neg, rightY_eq, P.flip_extrema.2]

theorem mixedArea_gcd (P Q : Polygon) :
    P.mixedArea Q = ∑ e ∈ P.edges, Q.h (P.normal e) *
      Int.gcd (P.displacement e).1 (P.displacement e).2 := by
  rw [P.mixedArea_edges]
  simp only [edgeLength_gcd]

end Polygon
end AlgebraicLifting.Intersection.Edge
