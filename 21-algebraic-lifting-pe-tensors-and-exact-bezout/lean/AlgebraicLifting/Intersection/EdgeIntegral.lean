import AlgebraicLifting.Intersection.EdgeSlopes
import AlgebraicLifting.Intersection.PickArea
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The upper envelope as a sum over exposed faces -/

noncomputable section
namespace AlgebraicLifting.Intersection.Edge
open scoped Pointwise
open Set MeasureTheory

namespace Polygon

def body (P : Polygon) := Pick.latticeHull P.pts
def roof (P : Polygon) := Pick.upper P.body

theorem body_add (P Q : Polygon) : (P + Q).body = P.body + Q.body := by
  let e : (ℤ × ℤ) →+ (ℝ × ℝ) := {
    toFun := Pick.embed
    map_zero' := by simp [Pick.embed]
    map_add' := by intro a b; simp [Pick.embed] }
  change convexHull ℝ (e '' ((P.pts + Q.pts : Finset _) : Set _)) =
    convexHull ℝ (e '' (P.pts : Set _)) + convexHull ℝ (e '' (Q.pts : Set _))
  rw [Finset.coe_add, Set.image_add, convexHull_add]

theorem body_flip (P : Polygon) : P.flip.body = Pick.mirror '' P.body := Pick.hull_flip

theorem xmin_le_xmax (P : Polygon) : P.xmin ≤ P.xmax := P.xmin_le (P.right_mem _)

theorem proj (P : Polygon) : Prod.fst '' P.body = Icc (P.xmin : ℝ) P.xmax := by
  apply Subset.antisymm
  · let L := LinearMap.fst ℝ ℝ ℝ
    change L '' convexHull ℝ _ ⊆ _
    rw [L.image_convexHull]
    apply convexHull_min _ (convex_Icc ..)
    rintro _ ⟨_, ⟨p,hp,rfl⟩,rfl⟩
    exact ⟨Int.cast_le.mpr (P.xmin_le hp), Int.cast_le.mpr (P.le_xmax hp)⟩
  exact Pick.proj_Icc (Pick.convex_hull _) ⟨_, Pick.mem_hull (P.left_mem _),rfl⟩
    ⟨_,Pick.mem_hull (P.right_mem _), rfl⟩

theorem flip_extrema (P : Polygon) : P.flip.xmin = P.xmin ∧ P.flip.xmax = P.xmax := by
  have he := P.flip.proj.symm.trans
    ((congrArg (Set.image Prod.fst) P.body_flip).trans ((Pick.proj_mirror _).trans P.proj))
  have h := Icc_eq_Icc_iff (Int.cast_le.mpr P.flip.xmin_le_xmax) |>.mp he
  exact ⟨Int.cast_injective h.1, Int.cast_injective h.2⟩

theorem supporting (P : Polygon) (s : ℝ) {z : ℝ × ℝ} (hz : z ∈ P.body) :
    z.2 - s*z.1 ≤ P.support s := by
  obtain ⟨v,hv,hmax⟩ := Pick.support_max _ P.ne s
  exact (hmax z hz).trans (P.score_le s hv)

theorem roof_on (P : Polygon) (s : ℝ) {x : ℝ}
    (hx : x ∈ Icc ((P.left s).1 : ℝ) (P.right s).1) :
    P.roof x = s*x + P.support s := by
  have hc : (x,s*x + P.support s) ∈ P.body := by
    apply Pick.chord_mem (Pick.convex_hull P.pts) _ _ hx
    · rw [show s*(P.left s).1 + P.support s = (P.left s).2 by unfold support score; ring]
      exact Pick.mem_hull (P.left_mem s)
    · rw [show s*(P.right s).1 + P.support s = (P.right s).2 by
        rw [← P.score_right s]; unfold score; ring]
      exact Pick.mem_hull (P.right_mem s)
  apply le_antisymm _ (Pick.le_upper (Pick.compact_hull _) hc)
  have hi := P.supporting s (Pick.upper_mem (Pick.compact_hull _)
    (show x ∈ Prod.fst '' P.body from ⟨_, hc, rfl⟩))
  change P.roof x - s*x ≤ P.support s at hi
  change P.roof x ≤ _
  linarith

theorem left_height (P : Polygon) (s : ℝ) :
    P.roof (P.left s).1 = (P.left s).2 := by
  rw [P.roof_on s (left_mem_Icc.mpr (Int.cast_le.mpr (P.ordered s))), support, score]
  ring

theorem right_height (P : Polygon) (s : ℝ) :
    P.roof (P.right s).1 = (P.right s).2 := by
  rw [P.roof_on s (right_mem_Icc.mpr (Int.cast_le.mpr (P.ordered s))), ← P.score_right, score]
  ring

/-- Signed area of one trapezoid between the upper envelope and the horizontal axis. -/
def trap (P : Polygon) (s : ℝ) : ℝ :=
  let l : ℝ := (P.left s).1
  let r : ℝ := (P.right s).1
  s*((r^2 - l^2)/2) + (r-l)*P.support s

theorem trap_integral (P : Polygon) (s : ℝ) :
    (∫ x in ((P.left s).1 : ℝ)..(P.right s).1, P.roof x) = P.trap s := by
  have h : EqOn P.roof (fun x => s*x + P.support s)
      (uIcc ((P.left s).1 : ℝ) (P.right s).1) := by
    rw [uIcc_of_le (Int.cast_le.mpr (P.ordered s))]
    exact fun _ hx => P.roof_on s hx
  rw [intervalIntegral.integral_congr h,
    intervalIntegral.integral_add (by exact (continuous_const.mul continuous_id').intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const_mul, integral_id,
      intervalIntegral.integral_const]
  rfl

def upperArea (P : Polygon) := ∫ x in (P.xmin : ℝ)..P.xmax, P.roof x

theorem upperArea_sum (P : Polygon) {S : Finset ℝ} (hP : P.slopes ⊆ S) :
    P.upperArea = ∑ s ∈ S, P.trap s := by
  have hn := P.slopes_ne.mono hP
  let D (a b : ℤ × ℤ) (w : ℝ) :=
    IntervalIntegrable P.roof volume (a.1 : ℝ) b.1 ∧
      (∫ x in (a.1 : ℝ)..b.1, P.roof x) = w
  have atom : ∀ s, D (P.left s) (P.right s) (P.trap s) := by
    intro s
    refine ⟨Pick.integrable_upper (Pick.compact_hull _) (Int.cast_le.mpr (P.ordered s))
      (Pick.proj_Icc (Pick.convex_hull _) ⟨_, Pick.mem_hull (P.left_mem s),rfl⟩
        ⟨_,Pick.mem_hull (P.right_mem s), rfl⟩), P.trap_integral s⟩
  have H := (stitch _ _ D P.trap atom (fun h k => ⟨h.1.trans k.1, by
    rw [← intervalIntegral.integral_add_adjacent_intervals h.1 k.1, h.2, k.2]⟩)
    S hn (fun _ _ => P.meeting hP)).2
  rw [P.left_eq hP hn, P.right_eq hP hn] at H
  exact H

theorem area (P : Polygon) :
    volume.real P.body = P.upperArea + P.flip.upperArea := by
  have H := Pick.area_integral (P := P.body) (Pick.compact_hull _) (Pick.convex_hull _)
    (Int.cast_le.mpr P.xmin_le_xmax) P.proj
  rw [H, upperArea, upperArea, roof, roof,
    P.body_flip, P.flip_extrema.1, P.flip_extrema.2]

end Polygon
end AlgebraicLifting.Intersection.Edge
