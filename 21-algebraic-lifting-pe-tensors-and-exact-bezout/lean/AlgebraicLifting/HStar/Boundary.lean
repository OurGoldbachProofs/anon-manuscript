import AlgebraicLifting.HStar.InteriorCounts

/-! The boundary contains a spanning set of at least d+1 lattice points. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStar
open Ehrhart MixedVolume Finset Polynomial
open scoped Pointwise

open Module
variable {ι : Type} [Fintype ι] {P : Set (ι → ℝ)}

theorem grid_boundary_span (hp : IntegralHull P) [Nonempty ι] :
    convexHull ℝ (embedZ '' (embedZ ⁻¹' (P \ interior P))) = P := by
  obtain ⟨V,hv,rfl⟩ := hp
  let S := convexHull ℝ (embedZ '' V)
  have hc : IsCompact S := (hv.image _).isCompact_convexHull _
  have hcv : Convex ℝ S := convex_convexHull _ _
  let B := embedZ ⁻¹' (S \ interior S)
  have hB : B.Finite := (grid_finite hc).subset (Set.preimage_mono Set.sdiff_subset)
  refine Set.Subset.antisymm (convexHull_min ((Set.image_preimage_subset _ _).trans
    Set.sdiff_subset) hcv) ?_
  have hsub : S.extremePoints ℝ ⊆ embedZ '' B := by
    intro x hx
    obtain ⟨z,_,he⟩ := extremePoints_convexHull_subset hx
    refine ⟨z,?_,he⟩
    show embedZ z ∈ S \ interior S
    rw [he]
    exact ⟨extremePoints_subset hx,fun hi =>
      Set.disjoint_left.mp (disjoint_interior_extremePoints S) hi hx⟩
  have h := closure_minimal (convexHull_mono (𝕜 := ℝ) hsub)
    ((hB.image _).isCompact_convexHull ℝ).isClosed
  rw [closure_convexHull_extremePoints hc hcv] at h
  exact h

theorem grid_boundary_card (hp : IntegralHull P) (hn : P.Nonempty) [Nonempty ι] :
    dim P + 1 + count (interior P) 1 ≤ count P 1 := by
  have hc : IsCompact P := by obtain ⟨_,hv,rfl⟩ := hp; exact (hv.image _).isCompact_convexHull _
  let A := embedZ ⁻¹' P
  let B := embedZ ⁻¹' (P \ interior P)
  let I := embedZ ⁻¹' (interior P)
  have ha : A.Finite := grid_finite hc
  have hb : B.Finite := ha.subset (Set.preimage_mono Set.sdiff_subset)
  have hi : I.Finite := ha.subset (Set.preimage_mono interior_subset)
  have hspan : convexHull ℝ (embedZ '' B) = P := grid_boundary_span hp
  have hne : B.Nonempty := Set.image_nonempty.mp (convexHull_nonempty_iff.mp (hspan.symm ▸ hn))
  let _ : Nonempty B := hne.to_subtype
  let _ : Fintype B := hb.fintype
  have hd : dim P + 1 ≤ B.ncard := by
    have h := finrank_vectorSpan_range_add_one_le ℝ (fun z : B => embedZ z.val)
    rw [← Set.image_eq_range,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at h
    have hd : vectorSpan ℝ (embedZ '' B) = vectorSpan ℝ P := by
      rw [← direction_affineSpan,← direction_affineSpan,← affineSpan_convexHull,hspan]
    rw [hd] at h
    exact h
  rw [count_one,count_one,Nat.card_coe_set_eq,Nat.card_coe_set_eq]
  have hdis : Disjoint B I := Set.disjoint_left.mpr fun _ h hi' => h.2 hi'
  have hu : B ∪ I = A := by
    ext x
    change (embedZ x ∈ P ∧ embedZ x ∉ interior P) ∨ embedZ x ∈ interior P ↔ embedZ x ∈ P
    exact ⟨fun h => h.elim And.left (fun hi' => interior_subset hi'),
      fun h => or_iff_not_imp_right.mpr (fun hi' => ⟨h,hi'⟩)⟩
  have he := Set.ncard_union_eq hdis hb hi
  rw [hu] at he
  exact (Nat.add_le_add_right hd _).trans he.ge

end AlgebraicLifting.HStar
