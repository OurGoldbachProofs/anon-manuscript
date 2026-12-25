import AlgebraicLifting.Intersection.EdgeFormula
import AlgebraicLifting.MixedVolume.VolumePlanar

/-! # Two non-axis-aligned triangles and the actual finite-field supports -/

noncomputable section
namespace AlgebraicLifting.Intersection.Edge
open scoped Pointwise
open Set MeasureTheory

namespace Examples

/-- A certified portion of the upper boundary and its signed integral. -/
def Strip (V : Finset (ℤ × ℤ)) (a b : ℤ) (A : ℝ) : Prop :=
  a ≤ b ∧ (a : ℝ) ∈ Prod.fst '' Pick.latticeHull V ∧ (b : ℝ) ∈ Prod.fst '' Pick.latticeHull V ∧
    (∫ x in (a : ℝ)..b, Pick.upper (Pick.latticeHull V) x) = A

theorem Strip.join {V : Finset (ℤ × ℤ)} {a b c : ℤ} {A B : ℝ}
    (h : Strip V a b A) (k : Strip V b c B) : Strip V a c (A+B) := by
  refine ⟨h.1.trans k.1,h.2.1,k.2.2.1,?_⟩
  have hi := Pick.integrable_upper (Pick.compact_hull V) (Int.cast_le.mpr h.1)
    (Pick.proj_Icc (Pick.convex_hull V) h.2.1 h.2.2.1)
  have ki := Pick.integrable_upper (Pick.compact_hull V) (Int.cast_le.mpr k.1)
    (Pick.proj_Icc (Pick.convex_hull V) k.2.1 k.2.2.1)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi ki, h.2.2.2, k.2.2.2]

theorem strip (V : Finset (ℤ × ℤ)) (a u b v : ℤ) (m c : ℝ)
    (ha : (a,u) ∈ V) (hb : (b,v) ∈ V) (hab : a ≤ b)
    (hu : (u : ℝ) = m*a+c) (hv : (v : ℝ) = m*b+c)
    (hs : ∀ z ∈ V, (z.2 : ℝ) ≤ m*z.1+c) :
    Strip V a b (((b : ℝ)-a)*(u+v)/2) := by
  have h₁ : ((a : ℝ),(u : ℝ)) ∈ Pick.latticeHull V := Pick.mem_hull ha
  have h₂ : ((b : ℝ),(v : ℝ)) ∈ Pick.latticeHull V := Pick.mem_hull hb
  refine ⟨hab,⟨_,h₁,rfl⟩,⟨_,h₂,rfl⟩,?_⟩
  rw [hu] at h₁
  rw [hv] at h₂
  have he : EqOn (Pick.upper (Pick.latticeHull V)) (fun x => m*x+c)
      (uIcc (a : ℝ) b) := by
    rw [uIcc_of_le (Int.cast_le.mpr hab)]
    intro x hx
    have hp := Pick.chord_mem (Pick.convex_hull V) h₁ h₂ hx
    apply le_antisymm _ (Pick.le_upper (Pick.compact_hull V) hp)
    obtain ⟨z,hz,hmax⟩ := Pick.support_max V ⟨_,ha⟩ m
    have H := hmax _ (Pick.upper_mem (Pick.compact_hull V)
      (show x ∈ Prod.fst '' Pick.latticeHull V from ⟨_,hp,rfl⟩))
    simp only at H
    linarith only [H,hs z hz]
  rw [intervalIntegral.integral_congr he,
    intervalIntegral.integral_add (by exact (continuous_const.mul continuous_id').intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const_mul, integral_id,
      intervalIntegral.integral_const, smul_eq_mul, hu, hv]
  ring

theorem area_of_strips {V : Finset (ℤ × ℤ)} {a b : ℤ} {A B : ℝ}
    (h : Strip V a b A) (k : Strip (Pick.flip V) a b B)
    (hv : ∀ z ∈ V, a ≤ z.1 ∧ z.1 ≤ b) : volume.real (Pick.latticeHull V) = A+B := by
  have hp : Prod.fst '' Pick.latticeHull V = Icc (a : ℝ) b := by
    apply Subset.antisymm _ (Pick.proj_Icc (Pick.convex_hull _) h.2.1 h.2.2.1)
    let L := LinearMap.fst ℝ ℝ ℝ
    change L '' convexHull ℝ _ ⊆ _
    rw [L.image_convexHull]
    apply convexHull_min _ (convex_Icc ..)
    rintro _ ⟨_, ⟨p,hp,rfl⟩,rfl⟩
    exact ⟨Int.cast_le.mpr (hv _ hp).1, Int.cast_le.mpr (hv _ hp).2⟩
  rw [Pick.area_integral (Pick.compact_hull _) (Pick.convex_hull _)
    (Int.cast_le.mpr h.1) hp, ← Pick.hull_flip, h.2.2.2, k.2.2.2]

def first : Polygon := ⟨{(0,0),(2,1),(1,3)}, by simp⟩
def second : Polygon := ⟨{(0,0),(3,0),(1,2)}, by simp⟩

theorem first_area : volume.real first.body = 5/2 := by
  have h := (strip first.pts 0 0 1 3 3 0 (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num [first])).join
    (strip first.pts 1 3 2 1 (-2) 5 (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num [first]))
  have k := strip (Pick.flip first.pts) 0 0 2 (-1) (-1/2) 0 (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num [first, Pick.flip])
  exact (area_of_strips h k (by decide)).trans (by norm_num)

theorem second_area : volume.real second.body = 3 := by
  have h := (strip second.pts 0 0 1 2 2 0 (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num [second])).join
    (strip second.pts 1 2 3 0 (-1) 3 (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num [second]))
  have k := strip (Pick.flip second.pts) 0 0 3 0 0 0 (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num [second, Pick.flip])
  exact (area_of_strips h k (by decide)).trans (by norm_num)

theorem nine_points : (first+second).pts =
    {(0,0),(3,0),(1,2),(2,1),(5,1),(3,3),(1,3),(4,3),(2,5)} := by decide +kernel

theorem sum_area : volume.real (first.body + second.body) = 29/2 := by
  rw [← Polygon.body_add]
  have h₁ := strip (first+second).pts 0 0 1 3 3 0 (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num [nine_points])
  have h₂ := strip (first+second).pts 1 3 2 5 2 1 (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num [nine_points])
  have h₃ := strip (first+second).pts 2 5 4 3 (-1) 7 (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num [nine_points])
  have h₄ := strip (first+second).pts 4 3 5 1 (-2) 11 (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num [nine_points])
  have k₁ := strip (Pick.flip (first+second).pts) 0 0 3 0 0 0 (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num [nine_points, Pick.flip])
  have k₂ := strip (Pick.flip (first+second).pts) 3 0 5 (-1) (-1/2) (3/2)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num [nine_points, Pick.flip])
  exact (area_of_strips (((h₁.join h₂).join h₃).join h₄) (k₁.join k₂) (by decide)).trans
    (by norm_num)

theorem triangle_mixedArea : first.mixedArea second = 9 := by
  rw [Polygon.mixedArea, sum_area, first_area, second_area]
  norm_num

theorem triangle_edgeSum :
    (∑ e ∈ first.edges, second.h (first.normal e) * first.edgeLength e) = 9 := by
  rw [← Polygon.mixedArea_edges, triangle_mixedArea]

open AlgebraicLifting.Core.F64 (poly newton poly_support mixed_volume terms)
def actual (a b : Fin 2) (hab : a ≠ b) : Polygon :=
  ⟨(poly a b).support.image (fun e => ((e 0 : ℤ), (e 1 : ℤ))),
    Finset.Nonempty.image (by rw [poly_support a b hab]; simp) _⟩

theorem actual_body (a b : Fin 2) (hab : a ≠ b) :
    (actual a b hab).body = newton (poly a b) := by
  rw [Polygon.body, actual, Pick.latticeHull, newton]
  simp only [Finset.coe_image, image_image, Pick.embed, Int.cast_natCast]

theorem actual_card (a b : Fin 2) (hab : a ≠ b) : (actual a b hab).pts.card = 28 := by
  apply Eq.trans _ (terms a b hab)
  apply Finset.card_image_of_injective
  intro e f he
  ext i
  fin_cases i
  · exact Nat.cast_injective (R := ℤ) (Prod.mk.inj he).1
  · exact Nat.cast_injective (R := ℤ) (Prod.mk.inj he).2

theorem actual_mixedArea :
    (actual 0 1 (by decide)).mixedArea (actual 1 0 (by decide)) = 3868 := by
  rw [Polygon.mixedArea, actual_body, actual_body]
  exact mixed_volume

theorem actual_edgeSum :
    (∑ e ∈ (actual 0 1 (by decide)).edges,
      (actual 1 0 (by decide)).h ((actual 0 1 (by decide)).normal e) *
        (actual 0 1 (by decide)).edgeLength e) = 3868 := by
  rw [← Polygon.mixedArea_edges, actual_mixedArea]

end Examples
end AlgebraicLifting.Intersection.Edge
