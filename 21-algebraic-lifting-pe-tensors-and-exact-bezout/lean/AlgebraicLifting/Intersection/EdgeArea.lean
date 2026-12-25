import AlgebraicLifting.Intersection.EdgeIntegral

/-! # Mixed area from the outer covectors of the first polygon

The mixed contribution of two parallel trapezoids is the horizontal
length of the first face times the support value of the second polygon,
plus the increment of `y₁ x₂`. The latter increments telescope to the
two vertical faces. -/

noncomputable section
namespace AlgebraicLifting.Intersection.Edge
open scoped Pointwise
open Set MeasureTheory

namespace Polygon
def dx (P : Polygon) (s : ℝ) : ℤ := (P.right s).1 - (P.left s).1
def dy (P : Polygon) (s : ℝ) : ℤ := (P.right s).2 - (P.left s).2

theorem dx_nonneg (P : Polygon) (s : ℝ) : 0 ≤ P.dx s := sub_nonneg.mpr (P.ordered s)
theorem dy_eq (P : Polygon) (s : ℝ) : (P.dy s : ℝ) = s * P.dx s := by
  have h := P.score_right s
  unfold support score at h
  rw [dx, dy, Int.cast_sub, Int.cast_sub]
  linarith

theorem dx_add (P Q : Polygon) (s : ℝ) :
    (P+Q).dx s = P.dx s + Q.dx s := by
  simp only [dx, left_add, right_add, Prod.fst_add]
  ring

theorem dy_add (P Q : Polygon) (s : ℝ) :
    (P+Q).dy s = P.dy s + Q.dy s := by
  simp only [dy, left_add, right_add, Prod.snd_add]
  ring

def cross (p q : ℤ × ℤ) : ℝ := p.2 * (q.1 : ℝ)

theorem trap_add (P Q : Polygon) (s : ℝ) :
    (P+Q).trap s = P.trap s + Q.trap s + P.dx s * Q.support s +
      (cross (P.right s) (Q.right s) - cross (P.left s) (Q.left s)) := by
  have hr : ((P.right s).2 : ℝ) = s*(P.right s).1 + P.support s := by
    rw [← P.score_right, score]; ring
  have hl : ((P.left s).2 : ℝ) = s*(P.left s).1 + P.support s := by
    rw [support, score]; ring
  simp only [trap, dx, cross, left_add, right_add, support_add, Prod.fst_add,
    Int.cast_add, Int.cast_sub, hr, hl]
  ring

def upperSum (P Q : Polygon) := ∑ s ∈ P.slopes, P.dx s * Q.support s

theorem upperSum_refine (P Q : Polygon) {S : Finset ℝ} (hP : P.slopes ⊆ S) :
    P.upperSum Q = ∑ s ∈ S, P.dx s * Q.support s := by
  apply Finset.sum_subset hP
  intro s _ hs
  rw [dx, P.zero_chord hs, sub_self, Int.cast_zero, zero_mul]

theorem cross_sum (P Q : Polygon) {S : Finset ℝ} (hP : P.slopes ⊆ S) (hQ : Q.slopes ⊆ S) :
    (∑ s ∈ S, (cross (P.right s) (Q.right s) - cross (P.left s) (Q.left s))) =
      P.roof P.xmax * Q.xmax - P.roof P.xmin * Q.xmin := by
  have hn := P.slopes_ne.mono hP
  have H := stitch (fun s => cross (P.left s) (Q.left s))
    (fun s => cross (P.right s) (Q.right s)) (fun a b w => w = b - a)
    (fun s => cross (P.right s) (Q.right s) - cross (P.left s) (Q.left s))
    (fun _ => rfl) (fun h k => by rw [h,k]; ring)
    S hn (fun _ _ h => by rw [P.meeting hP h, Q.meeting hQ h])
  refine H.trans ?_
  rw [cross, cross, ← P.right_height, ← P.left_height, P.right_eq hP, P.left_eq hP,
    Q.right_eq hQ, Q.left_eq hQ]

theorem upperArea_add (P Q : Polygon) :
    (P+Q).upperArea = P.upperArea + Q.upperArea + P.upperSum Q +
      (P.roof P.xmax * Q.xmax - P.roof P.xmin * Q.xmin) := by
  let S := P.slopes ∪ Q.slopes ∪ (P+Q).slopes
  have hp : P.slopes ⊆ S := Finset.subset_union_left.trans Finset.subset_union_left
  have hq : Q.slopes ⊆ S := Finset.subset_union_right.trans Finset.subset_union_left
  have hr : (P+Q).slopes ⊆ S := Finset.subset_union_right
  rw [(P+Q).upperArea_sum hr, P.upperArea_sum hp, Q.upperArea_sum hq,
    P.upperSum_refine Q hp, ← P.cross_sum Q hp hq]
  simp only [trap_add, Finset.sum_add_distrib]

def height (P : Polygon) (x : ℤ) : ℝ := P.roof x + P.flip.roof x

theorem height_nonneg (P : Polygon) {x : ℤ} (hx : P.xmin ≤ x) (hx' : x ≤ P.xmax) :
    0 ≤ P.height x := by
  have h : (x : ℝ) ∈ Prod.fst '' P.body :=
    P.proj.ge ⟨Int.cast_le.mpr hx, Int.cast_le.mpr hx'⟩
  have hm := Pick.lower_le (P := P.body) (Pick.compact_hull _)
    (Pick.upper_mem (Pick.compact_hull _) h)
  rw [height, roof, roof, body_flip]
  exact neg_le_iff_add_nonneg.mp hm

/-- Planar polarization, normalized to one on two unit simplices. -/
def mixedArea (P Q : Polygon) : ℝ :=
  volume.real (P.body + Q.body) - volume.real P.body - volume.real Q.body

theorem mixedArea_comm (P Q : Polygon) : P.mixedArea Q = Q.mixedArea P := by
  rw [mixedArea, mixedArea, add_comm P.body Q.body, sub_right_comm]

/-- Includes a possibly empty vertical face on each side, and counts
both sides of a one-dimensional hull. -/
theorem mixedArea_formula (P Q : Polygon) :
    P.mixedArea Q = P.upperSum Q + P.flip.upperSum Q.flip +
      P.height P.xmax * Q.xmax + P.height P.xmin * (-(Q.xmin : ℝ)) := by
  rw [mixedArea, ← body_add, (P+Q).area, P.area, Q.area, flip_add,
    upperArea_add, upperArea_add, P.flip_extrema.1, P.flip_extrema.2,
    Q.flip_extrema.1, Q.flip_extrema.2, height, height]
  ring

theorem support_mono {Q R : Polygon} (h : Q.body ⊆ R.body) (s : ℝ) :
    Q.support s ≤ R.support s :=
  R.supporting s (h (Pick.mem_hull (Q.left_mem s)))

theorem upperSum_mono (P : Polygon) {Q R : Polygon} (h : Q.body ⊆ R.body) :
    P.upperSum Q ≤ P.upperSum R :=
  Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (support_mono h s)
    (Int.cast_nonneg (P.dx_nonneg s))

theorem mixedArea_mono_right (P : Polygon) {Q R : Polygon} (h : Q.body ⊆ R.body) :
    P.mixedArea Q ≤ P.mixedArea R := by
  have hf : Q.flip.body ⊆ R.flip.body := by
    rw [body_flip, body_flip]; exact image_mono h
  have hp := image_mono (f := Prod.fst) h
  rw [Q.proj, R.proj] at hp
  have hl := hp (left_mem_Icc.mpr (Int.cast_le.mpr Q.xmin_le_xmax))
  have hr := hp (right_mem_Icc.mpr (Int.cast_le.mpr Q.xmin_le_xmax))
  rw [mixedArea_formula, mixedArea_formula]
  exact add_le_add (add_le_add (add_le_add (P.upperSum_mono h) (P.flip.upperSum_mono hf))
    (mul_le_mul_of_nonneg_left hr.2 (P.height_nonneg P.xmin_le_xmax le_rfl)))
      (mul_le_mul_of_nonneg_left (neg_le_neg hl.1) (P.height_nonneg le_rfl P.xmin_le_xmax))

theorem mixedArea_mono {P Q R S : Polygon} (h : P.body ⊆ R.body) (k : Q.body ⊆ S.body) :
    P.mixedArea Q ≤ R.mixedArea S := by
  apply le_trans (P.mixedArea_mono_right k)
  rw [mixedArea_comm, R.mixedArea_comm]
  exact S.mixedArea_mono_right h

end Polygon
end AlgebraicLifting.Intersection.Edge
