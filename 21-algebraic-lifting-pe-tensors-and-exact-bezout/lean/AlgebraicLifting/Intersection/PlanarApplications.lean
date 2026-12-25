import AlgebraicLifting.Intersection.BernsteinEquality
import AlgebraicLifting.Intersection.EdgeTransverse
import AlgebraicLifting.MixedVolume.VolumePlanar

/-! # Intersection counts for explicit Newton polygons -/
noncomputable section
namespace AlgebraicLifting.Intersection
open MixedVolume MvPolynomial Finset

namespace Edge.Examples

/-- No coefficient genericity is needed. The two actual Newton triangles
do not share a normal, so even inseparable systems have total length nine. -/
theorem triangles_exact {K : Type} [Field K] [IsAlgClosed K]
    (f : Fin 2 → MvPolynomial (Fin 2) K)
    (hf : ∀ i, (triangles i).body = hull ((f i).support.image Finsupp.equivFunOnFinite)) :
    ∑ x ∈ (triangles_finite f hf).1.toFinset, multiplicity f x = 9 := by
  have h := bernsteinEquality triangles f (triangles_slice f hf) (triangles_condition f hf)
    (triangles_finite f hf).1.toFinset (fun _ => Set.Finite.mem_toFinset _)
  rw [volume_triangles] at h
  exact_mod_cast h

end Edge.Examples
namespace Field64
open AlgebraicLifting.Core.F64

def system : Fin 2 → MvPolynomial (Fin 2) K := ![poly 0 1, poly 1 0]

theorem constant_support (a b : Fin 2) (hab : a ≠ b) : 0 ∈ (poly a b).support := by
  obtain ⟨i,h⟩ := hull_vertices (0,0) (by decide)
  obtain ⟨hx,hy⟩ := Prod.mk.inj h
  rw [poly_support a b hab]
  exact mem_image.mpr ⟨i, mem_univ _, by simp [power,hx,hy]⟩

theorem affine_bound (Z : Finset (Fin 2 → K)) (hz : ∀ x ∈ Z, IsIsolatedZero system x) :
    ∑ x ∈ Z, multiplicity system x ≤ 3868 := by
  have h0 (i) : 0 ∈ (system i).support := by
    rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
    · exact constant_support 0 1 (by decide)
    exact constant_support 1 0 (by decide)
  let P (i) : MixedVolume.Poly (Fin 2) :=
    ⟨(system i).support.image Finsupp.equivFunOnFinite, ⟨_, mem_image_of_mem _ (h0 i)⟩⟩
  have hs (i) : system i ∈ MixedVolume.slice K (P i).body :=
    MixedVolume.mem_slice.mpr fun _ he => hull_mem (mem_image_of_mem _ he)
  have hp (i) : 0 ∈ (P i).body := by
    have h := hull_mem (V := (P i).verts) (mem_image_of_mem Finsupp.equivFunOnFinite (h0 i))
    have he : embed (Finsupp.equivFunOnFinite (0 : Fin 2 →₀ ℕ)) = 0 := by ext; simp [embed]
    rw [he] at h
    exact h
  have H := affineMultiplicityBKK P system hs hp Z hz
  rw [show MixedVolume.mixedVolume (fun i => (P i).body) = 3868 from mixedVolume_field64] at H
  exact_mod_cast H

end Field64
end AlgebraicLifting.Intersection
