import AlgebraicLifting.Intersection.EdgeCriterion
import AlgebraicLifting.Intersection.FaceFinite

/-! # A finite determinant test for sparse triangle systems

If no chord of the first generating set is parallel to a chord of the
second one, there is no common normal. Combined with exact Newton hulls
this checks the facial condition for all nonzero integral weights. -/

noncomputable section
namespace AlgebraicLifting.Intersection.Edge
open scoped Pointwise
open Set MeasureTheory

open MixedVolume
namespace Polygon

theorem reflect_mem (P : Polygon) {z : ℤ × ℤ} (h : z ∈ P.flip.pts) :
    reflect z ∈ P.pts := by
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
  simpa [reflect] using hv

theorem endpoints_mem (P : Polygon) (e : Direction) :
    P.start e ∈ P.pts ∧ P.finish e ∈ P.pts := by
  rcases e with (s|s)|(_|_)
  · exact ⟨P.right_mem s, P.left_mem s⟩
  · exact ⟨P.reflect_mem (P.flip.left_mem s), P.reflect_mem (P.flip.right_mem s)⟩
  · refine ⟨P.left_mem (P.slopes.max' P.slopes_ne),?_⟩
    rw [finish, ← P.flip_extrema.1]
    exact P.reflect_mem (P.flip.left_mem (P.flip.slopes.max' P.flip.slopes_ne))
  refine ⟨?_,P.right_mem (P.slopes.min' P.slopes_ne)⟩
  rw [start, ← P.flip_extrema.2]
  exact P.reflect_mem (P.flip.right_mem (P.flip.slopes.min' P.flip.slopes_ne))

def Transverse (P Q : Polygon) :=
  ∀ p ∈ P.pts, ∀ q ∈ P.pts, p ≠ q →
    ∀ u ∈ Q.pts, ∀ v ∈ Q.pts, u ≠ v →
      (q.1-p.1)*(v.2-u.2) ≠ (q.2-p.2)*(v.1-u.1)

theorem normals_disjoint (P Q : Polygon) (h : P.Transverse Q) :
    Disjoint (P.edges.image P.normal) (Q.edges.image Q.normal) := by
  apply Finset.disjoint_left.mpr
  intro n hp hq
  obtain ⟨e,he,hne⟩ := Finset.mem_image.mp hp
  obtain ⟨f,hf,hnf⟩ := Finset.mem_image.mp hq
  obtain ⟨ha,hb⟩ := P.endpoints_mem e
  obtain ⟨hc,hd⟩ := Q.endpoints_mem f
  apply h _ ha _ hb (P.edge_endpoints_ne he) _ hc _ hd (Q.edge_endpoints_ne hf)
  change (P.displacement e).1 * (Q.displacement f).2 =
    (P.displacement e).2 * (Q.displacement f).1
  have p := P.rotated e
  have q := Q.rotated f
  rw [hne] at p
  rw [hnf] at q
  obtain ⟨p₁,p₂⟩ := Prod.mk.inj p
  obtain ⟨q₁,q₂⟩ := Prod.mk.inj q
  rw [p₁,q₁,neg_eq_iff_eq_neg.mp p₂,neg_eq_iff_eq_neg.mp q₂]
  ring

end Polygon
namespace Examples

theorem transverse : first.Transverse second := by
  unfold Polygon.Transverse
  decide +kernel

theorem triangles_disjoint : Disjoint (normals (triangles 0)) (normals (triangles 1)) := by
  rw [normals,normals,planar_triangles.1,planar_triangles.2]
  exact first.normals_disjoint second transverse

variable {K : Type} [Field K]

theorem triangles_condition (f : Fin 2 → MvPolynomial (Fin 2) K)
    (hf : ∀ i, (triangles i).body = hull ((f i).support.image Finsupp.equivFunOnFinite)) :
    BernsteinCondition triangles f :=
  bernsteinCondition_no_common triangles f hf triangles_disjoint

theorem triangles_slice (f : Fin 2 → MvPolynomial (Fin 2) K)
    (hf : ∀ i, (triangles i).body = hull ((f i).support.image Finsupp.equivFunOnFinite)) :
    ∀ i, f i ∈ slice K (triangles i).body := by
  intro i
  rw [hf]
  exact mem_slice.mpr (fun _ he => hull_mem (Finset.mem_image_of_mem _ he))

theorem triangles_finite [IsAlgClosed K] (f : Fin 2 → MvPolynomial (Fin 2) K)
    (hf : ∀ i, (triangles i).body = hull ((f i).support.image Finsupp.equivFunOnFinite)) :
    {x | TorusZero f x}.Finite ∧ ∀ x, TorusZero f x → IsIsolatedZero f x :=
  bernsteinFiniteness triangles f (triangles_slice f hf) (triangles_condition f hf)

theorem triangles_all_roots [IsAlgClosed K] (f : Fin 2 → MvPolynomial (Fin 2) K)
    (hf : ∀ i, (triangles i).body = hull ((f i).support.image Finsupp.equivFunOnFinite)) :
    ∑ x ∈ (triangles_finite f hf).1.toFinset, multiplicity f x ≤ 9 := by
  apply triangles_multiplicity f (triangles_slice f hf)
  intro x hx
  exact (triangles_finite f hf).2 x ((triangles_finite f hf).1.mem_toFinset.mp hx)

end Examples
end AlgebraicLifting.Intersection.Edge
