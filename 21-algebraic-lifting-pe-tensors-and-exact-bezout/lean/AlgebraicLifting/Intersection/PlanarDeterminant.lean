import AlgebraicLifting.MixedVolume.BlockSimplex
import AlgebraicLifting.Intersection.DegenerateArea
import AlgebraicLifting.Intersection.EdgeVolume

/-! # The determinant of a pair of segment directions -/
noncomputable section
namespace AlgebraicLifting.Intersection.Edge
open Set MeasureTheory Pick
open scoped Pointwise

def planeMap (u v : ℝ × ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] ℝ × ℝ :=
  (LinearEquiv.finTwoArrow ℝ ℝ).toLinearMap.comp
    (Matrix.toLin' !![u.1, v.1; u.2, v.2])

theorem planeMap_volume (u v : ℝ × ℝ) (S : Set (Fin 2 → ℝ)) :
    volume.real (planeMap u v '' S) = |u.1 * v.2 - v.1 * u.2| * volume.real S := by
  let M := !![u.1, v.1; u.2, v.2]
  change volume.real ((LinearEquiv.finTwoArrow ℝ ℝ ∘ Matrix.toLin' M) '' S) = _
  have he := MixedVolume.volume_pair (Matrix.toLin' M '' S)
  rw [image_image] at he
  refine he.symm.trans ?_
  rw [Measure.real, Measure.addHaar_image_linearMap,
    LinearMap.det_toLin', Matrix.det_fin_two, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  rfl

theorem planeMap_axis (u v : ℝ × ℝ) (i : Fin 2) :
    planeMap u v (Pi.single i 1) = ![u,v] i := by
  rw [planeMap,LinearMap.comp_apply, Matrix.toLin'_apply, Matrix.mulVec_single_one]
  fin_cases i <;> rfl

theorem segment_sum_area (u v : ℝ × ℝ) :
    volume.real (segment ℝ 0 u + segment ℝ 0 v) = |u.1*v.2 - v.1*u.2| := by
  let S : Set (Fin 2 → ℝ) := Icc 0 1
  have hs : volume.real S = 1 := by simp [S,Measure.real,Real.volume_Icc_pi]
  have he : planeMap u v '' S = segment ℝ 0 u + segment ℝ 0 v := by
    change planeMap u v '' Icc 0 1 = _
    rw [← uIcc_of_le (zero_le_one : (0 : Fin 2 → ℝ) ≤ 1), ← parallelepiped_single,
      image_parallelepiped, parallelepiped_eq_sum_segment, Fin.sum_univ_two]
    simp [planeMap_axis]
  rw [← he,planeMap_volume,hs,mul_one]

theorem segment_base (a b : ℝ × ℝ) :
    segment ℝ a b = {a} + segment ℝ 0 (b-a) := by
  rw [singleton_add,segment_translate_image, add_zero, add_sub_cancel]

theorem area_translate (a : ℝ × ℝ) (S : Set (ℝ × ℝ)) :
    volume.real ({a} + S) = volume.real S := by
  let : Measure.IsAddLeftInvariant (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]; infer_instance
  rw [singleton_add, image_add_left, Measure.real, measure_preimage_add]
  rfl

theorem Polygon.mixedArea_det (P Q : Polygon) {a b c d : ℝ × ℝ}
    (hp : P.body = segment ℝ a b) (hq : Q.body = segment ℝ c d) :
    P.mixedArea Q = |(b.1-a.1)*(d.2-c.2) - (d.1-c.1)*(b.2-a.2)| := by
  rw [mixedArea, P.area_of_empty_interior (by rw [hp,segment_empty_interior]),
    Q.area_of_empty_interior (by rw [hq,segment_empty_interior]),sub_zero,sub_zero,
    hp,hq,segment_base a b,segment_base c d,add_add_add_comm,
    singleton_add_singleton,area_translate,segment_sum_area]
  rfl

theorem Polygon.segments_span (P Q : Polygon) {a b c d : ℝ × ℝ}
    (hp : P.body = segment ℝ a b) (hq : Q.body = segment ℝ c d)
    (hn : (b.1-a.1)*(d.2-c.2) ≠ (d.1-c.1)*(b.2-a.2)) :
    (interior (P.body + Q.body)).Nonempty := by
  by_contra he
  have h := P.mixedArea_flat_sum Q (not_nonempty_iff_eq_empty.mp he)
  rw [P.mixedArea_det Q hp hq, abs_eq_zero, sub_eq_zero] at h
  exact hn h

theorem Polygon.edge_sum_comm (P Q : Polygon) :
    (∑ e ∈ P.edges, Q.h (P.normal e) * P.edgeLength e) =
      ∑ e ∈ Q.edges, P.h (Q.normal e) * Q.edgeLength e := by
  rw [← mixedArea_edges, ← mixedArea_edges, mixedArea_comm]

theorem axis_triangle (u v : ℝ × ℝ) :
    planeMap u v '' MixedVolume.unitSimplex (Fin 2) = convexHull ℝ {0,u,v} := by
  have ha (i : Fin 2) :
      MixedVolume.embed (Pi.single i (1 : ℕ)) = (Pi.single i 1 : Fin 2 → ℝ) := by
    ext j
    simp [MixedVolume.embed,Pi.single_apply]
  have hz : MixedVolume.embed (0 : Fin 2 → ℕ) = 0 := by ext; simp [MixedVolume.embed]
  rw [MixedVolume.unitSimplex, MixedVolume.hull, LinearMap.image_convexHull,
    Finset.coe_insert, Finset.coe_image,Finset.coe_univ, image_insert_eq, hz, image_insert_eq,
    map_zero, image_image, image_image]
  simp only [ha, planeMap_axis]
  congr 1
  ext p
  simp
  tauto

theorem triangle_area (a b c : ℝ × ℝ) :
    2 * volume.real (convexHull ℝ {a,b,c}) =
      |(b.1-a.1)*(c.2-a.2) - (c.1-a.1)*(b.2-a.2)| := by
  have h : ({a,b,c} : Set (ℝ × ℝ)) = {a} + {0,b-a,c-a} := by
    rw [singleton_add, image_insert_eq, image_insert_eq, image_singleton]
    simp
  rw [h, convexHull_add, convexHull_singleton, area_translate, ← axis_triangle,
    planeMap_volume, MixedVolume.simplex_volume]
  norm_num
  ring

/-- Pick's formula detects unimodularity without a choice of orientation. -/
theorem Polygon.unimodular_iff (P : Polygon) (a b c : ℤ × ℤ)
    (h : P.body = convexHull ℝ {embed a, embed b, embed c})
    (hi : (interior P.body).Nonempty) :
    |(b.1-a.1)*(c.2-a.2) - (c.1-a.1)*(b.2-a.2)| = 1 ↔
      inside P.body = 0 ∧ boundary P.body = 3 := by
  have he : 2 * volume.real P.body =
      (↑|(b.1-a.1)*(c.2-a.2) - (c.1-a.1)*(b.2-a.2)| : ℝ) := by
    rw [h,triangle_area]
    simp [embed]
  have hp := P.pick hi
  constructor
  · intro hd
    have hab : a ≠ b := by
      rintro rfl
      simp at hd
    have hac : a ≠ c := by
      rintro rfl
      simp at hd
    have hbc : b ≠ c := by
      rintro rfl
      simp at hd
    have hc : 3 ≤ count P.body := by
      have sub : ({a,b,c} : Set (ℤ × ℤ)) ⊆ lattice P.body := by
        intro x hx
        apply show embed x ∈ P.body → x ∈ lattice P.body from fun H => H
        rw [h]
        apply subset_convexHull ℝ _
        simp only [mem_insert_iff, mem_singleton_iff] at hx
        rcases hx with rfl|rfl|rfl <;> simp
      have ht := Set.ncard_le_ncard sub P.finite_lattice
      simpa [count,hab,hac,hbc] using ht
    rw [P.count_partition] at hc
    rw [hd,Int.cast_one] at he
    have hc' : (3 : ℝ) ≤ inside P.body + (boundary P.body : ℝ) := by exact_mod_cast hc
    have hz : (inside P.body : ℝ) = 0 := by
      linarith only [he,hp,hc', Nat.cast_nonneg (α := ℝ) (inside P.body)]
    have hb : (boundary P.body : ℝ) = 3 := by linarith only [hp,he,hz]
    exact ⟨by exact_mod_cast hz, by exact_mod_cast hb⟩
  rintro ⟨hz,hb⟩
  rw [hz,hb] at hp
  norm_num at hp
  apply Int.cast_injective (α := ℝ)
  rw [← he,Int.cast_one]
  linarith

theorem Polygon.self_edge_sum (P : Polygon) :
    (∑ e ∈ P.edges, P.h (P.normal e) * P.edgeLength e) = 2 * volume.real P.body := by
  let L := LinearEquiv.finTwoArrow ℝ ℝ
  let T := L.symm '' P.body
  have hb : L '' T = P.body := by simp [T,image_image]
  obtain ⟨v,hv⟩ := P.ne
  have hn : T.Nonempty := ⟨_,mem_image_of_mem _ (mem_hull hv)⟩
  have hc : Convex ℝ T := (convex_hull _).linear_image L.symm.toLinearMap
  have hm := MixedVolume.mixedVolume_unmixed T hc hn
  rw [MixedVolume.mixedVolume_planar,MixedVolume.volume_pair (T+T),
    MixedVolume.volume_pair T,image_add] at hm
  change volume.real (L '' T + L '' T) - volume.real (L '' T) - volume.real (L '' T) =
    _ * volume.real (L '' T) at hm
  rw [hb] at hm
  rw [← mixedArea_edges, mixedArea, hm]
  norm_num

theorem Polygon.unit_edge_sum (P : Polygon)
    (h : P.body = convexHull ℝ {(0,0),(1,0),(0,1)}) :
    (∑ e ∈ P.edges, P.h (P.normal e) * P.edgeLength e) = 1 := by
  rw [self_edge_sum,h,triangle_area]
  norm_num

end AlgebraicLifting.Intersection.Edge
