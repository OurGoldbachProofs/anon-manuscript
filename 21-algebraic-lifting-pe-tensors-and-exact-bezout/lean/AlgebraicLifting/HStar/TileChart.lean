import AlgebraicLifting.HStar.Lower

/-! Transport to a full-dimensional configuration indexed by all lattice points. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStar
open Ehrhart MixedVolume Finset Polynomial
open scoped Pointwise

open Module

variable {ι : Type} [Fintype ι] {P : Set (ι → ℝ)}

theorem tile_chart (hp : IntegralHull P) (hn : P.Nonempty) :
    ∃ Q : Set (Fin (dim P) → ℝ), IntegralHull Q ∧ (interior Q).Nonempty ∧
      hStar P = hStar Q ∧
      ∀ t, 0 < t → count (intrinsicInterior ℝ P) t = count (interior Q) t := by
  obtain ⟨V,hv,rfl⟩ := hp
  obtain ⟨a,ha⟩ := Set.image_nonempty.mp (convexHull_nonempty_iff.mp hn)
  let _ := integral_direction ha
  let D := (affineSpan ℝ (convexHull ℝ (embedZ '' V))).direction
  let b := Free.chooseBasis ℤ (induced D)
  let J := Free.ChooseBasisIndex ℤ (induced D)
  obtain ⟨Q,hq,hi,hd,hh,ht⟩ := lattice_chart ⟨V,hv,rfl⟩
    (subset_convexHull ℝ _ (Set.mem_image_of_mem _ ha)) (convex_convexHull _ _)
    (b.reindex (Fintype.equivFin J))
  rw [Fintype.card_fin] at hd
  rw [hd]
  exact ⟨Q,hq,hi,hh,ht⟩

theorem tile_points {d : ℕ} {Q : Set (Fin d → ℝ)} (hp : IntegralHull Q)
    (hi : 0 < count (interior Q) 1) :
    ∃ (α : Type) (_ : Fintype α) (v : α → Fin d → ℤ) (o : α),
      Function.Injective v ∧ Q = convexHull ℝ (Set.range (embedZ ∘ v)) ∧
      embedZ (v o) ∈ interior Q ∧ Fintype.card α = count Q 1 := by
  rw [count_one] at hi
  obtain ⟨⟨x,hx⟩⟩ := (Nat.card_pos_iff.mp hi).1
  have hc : IsCompact Q := by
    obtain ⟨V,hV,rfl⟩ := hp
    exact (hV.image _).isCompact_convexHull ℝ
  let A := embedZ ⁻¹' Q
  let _ : Fintype A := (grid_finite hc).fintype
  let o : A := ⟨x,show embedZ x ∈ Q from interior_subset hx⟩
  refine ⟨A,inferInstance,Subtype.val,o,Subtype.val_injective,?_,hx,?_⟩
  · exact (all_lattice hp).symm.trans (congrArg (convexHull ℝ) (Set.image_eq_range _ _))
  rw [count_one,Nat.card_eq_fintype_card]

end AlgebraicLifting.HStar
