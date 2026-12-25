import AlgebraicLifting.Intersection.EdgeExamples
import AlgebraicLifting.Intersection.EdgeComplete
import AlgebraicLifting.Intersection.MultiplicityBKK
import AlgebraicLifting.MixedVolume.VolumeTorusLaurent

/-! # The coordinate-space mixed volume and planar edge sums -/

noncomputable section
namespace AlgebraicLifting.Intersection.Edge
open scoped Pointwise
open Set MeasureTheory

open MixedVolume

def planar (P : MixedVolume.Poly (Fin 2)) : Polygon :=
  ⟨P.verts.image (fun v => ((v 0 : ℤ),(v 1 : ℤ))), P.ne.image _⟩

def signedPlanar (P : SignedPoly (Fin 2)) : Polygon :=
  ⟨P.verts.image (fun v => (v 0,v 1)), P.ne.image _⟩

theorem planar_body (P : MixedVolume.Poly (Fin 2)) :
    LinearEquiv.finTwoArrow ℝ ℝ '' P.body = (planar P).body := by
  let L := (LinearEquiv.finTwoArrow ℝ ℝ).toLinearMap
  change L '' _ = _
  rw [MixedVolume.Poly.body, hull, L.image_convexHull, Polygon.body, planar,
    Pick.latticeHull, Finset.coe_image, image_image, image_image]
  simp only [Pick.embed, Int.cast_natCast]
  rfl

theorem signedPlanar_body (P : SignedPoly (Fin 2)) :
    LinearEquiv.finTwoArrow ℝ ℝ '' P.body = (signedPlanar P).body := by
  let L := (LinearEquiv.finTwoArrow ℝ ℝ).toLinearMap
  change L '' _ = _
  rw [SignedPoly.body, L.image_convexHull, Polygon.body, signedPlanar,
    Pick.latticeHull, Finset.coe_image, image_image, image_image]
  rfl

theorem planar_volume (P : Fin 2 → MixedVolume.Poly (Fin 2)) :
    mixedVolume (fun i => (P i).body) = (planar (P 0)).mixedArea (planar (P 1)) := by
  rw [mixedVolume_planar, volume_pair, volume_pair (P 0).body, volume_pair (P 1).body,
    Set.image_add, planar_body, planar_body, Polygon.mixedArea]

theorem signedPlanar_volume (P : Fin 2 → SignedPoly (Fin 2)) :
    mixedVolume (fun i => (P i).body) = (signedPlanar (P 0)).mixedArea (signedPlanar (P 1)) := by
  rw [mixedVolume_planar, volume_pair, volume_pair (P 0).body, volume_pair (P 1).body,
    Set.image_add, signedPlanar_body, signedPlanar_body, Polygon.mixedArea]

theorem signedPlanar_lattice (P : Fin 2 → SignedPoly (Fin 2)) :
    let U := signedPlanar (P 0)
    let V := signedPlanar (P 1)
    mixedVolume (fun i => (P i).body) =
      (Pick.count (U.body + V.body) : ℝ) - Pick.count U.body - Pick.count V.body + 1 :=
  (signedPlanar_volume P).trans (Polygon.mixedArea_lattice _ _)

theorem signedPlanar_edges (P : Fin 2 → SignedPoly (Fin 2)) :
    let U := signedPlanar (P 0)
    let V := signedPlanar (P 1)
    mixedVolume (fun i => (P i).body) =
      ∑ e ∈ U.edges, V.h (U.normal e) * U.edgeLength e :=
  (signedPlanar_volume P).trans (Polygon.mixedArea_edges _ _)

/-- Sparse local intersection bound without generic smoothness, evaluated
on the primitive normals of the first row. -/
theorem multiplicity_edges {K : Type} [Field K]
    (P : Fin 2 → MixedVolume.Poly (Fin 2)) (f : Fin 2 → MvPolynomial (Fin 2) K)
    (hs : ∀ i, f i ∈ slice K (P i).body)
    (Z : Finset (Fin 2 → K)) (hz : ∀ x ∈ Z, IsIsolatedZero f x)
    (h : (∀ i, 0 ∈ (P i).body) ∨ (∀ x ∈ Z, ∀ i, x i ≠ 0)) :
    let U := planar (P 0)
    let V := planar (P 1)
    ((∑ x ∈ Z, multiplicity f x : ℕ) : ℝ) ≤
      ∑ e ∈ U.edges, V.h (U.normal e) * U.edgeLength e :=
  (multiplicityBKK P f hs Z hz h).trans_eq ((planar_volume P).trans
    (Polygon.mixedArea_edges _ _))

namespace Examples

def triangles : Fin 2 → MixedVolume.Poly (Fin 2) :=
  ![⟨{![0,0],![2,1],![1,3]}, by simp⟩, ⟨{![0,0],![3,0],![1,2]}, by simp⟩]

theorem planar_triangles : planar (triangles 0) = first ∧ planar (triangles 1) = second := by
  constructor <;> apply Polygon.ext <;> decide +kernel

theorem volume_triangles : mixedVolume (fun i => (triangles i).body) = 9 := by
  rw [planar_volume,planar_triangles.1,planar_triangles.2,triangle_mixedArea]

theorem triangles_multiplicity {K : Type} [Field K] (f : Fin 2 → MvPolynomial (Fin 2) K)
    (hs : ∀ i, f i ∈ slice K (triangles i).body)
    (Z : Finset (Fin 2 → K)) (hz : ∀ x ∈ Z, IsIsolatedZero f x) :
    ∑ x ∈ Z, multiplicity f x ≤ 9 := by
  have ho : ∀ i, 0 ∈ (triangles i).body := by
    intro i
    have hh : (0 : Fin 2 → ℕ) ∈ (triangles i).verts := by fin_cases i <;> decide +kernel
    have hv := hull_mem hh
    rw [show MixedVolume.embed (0 : Fin 2 → ℕ) = 0 by ext; simp [MixedVolume.embed]] at hv
    exact hv
  have hb := affineMultiplicityBKK triangles f hs ho Z hz
  rw [volume_triangles] at hb
  exact_mod_cast hb

end Examples
end AlgebraicLifting.Intersection.Edge
