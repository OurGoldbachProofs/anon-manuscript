import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Hermitian
open Matrix

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Selected positions use their diagonal entries and all other rows come from H. -/
theorem mixed_principal (H : Matrix ι ι R) (d : ι → R) (s : Finset ι) :
    (Matrix.of (s.piecewise (diagonal d) H)).det = (∏ i ∈ s, d i) *
      (H.submatrix (Subtype.val : {i // i ∉ s} → ι) Subtype.val).det := by
  let e := Equiv.sumCompl (· ∈ s)
  let D := diagonal (fun i : {i // i ∈ s} => d i.val)
  let C := H.submatrix (Subtype.val : {i // i ∉ s} → ι) (Subtype.val : {i // i ∈ s} → ι)
  have he : reindex e.symm e.symm (Matrix.of (s.piecewise (diagonal d) H)) =
      fromBlocks D 0 C (H.submatrix (Subtype.val : {i // i ∉ s} → ι) Subtype.val) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        by_cases h : i = j
        · subst j
          simp [reindex_apply, e, D, Finset.piecewise, i.property]
        · have hij : i.val ≠ j.val := fun he => h (Subtype.ext he)
          simp [reindex_apply, e, D, Finset.piecewise, i.property, h, hij]
      | inr j =>
        have hij : i.val ≠ j.val := fun h => j.property (h ▸ i.property)
        simp [reindex_apply, e, Finset.piecewise, i.property, hij]
    | inr i =>
      cases j <;> simp [reindex_apply, e, C, Finset.piecewise, i.property]
  rw [← det_reindex_self e.symm, he, det_fromBlocks_zero₁₂, det_diagonal,
    Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl)]
/-- Diagonal expansion over a ring, including rings with nilpotent elements. -/
theorem principal_expansion (H : Matrix ι ι R) (d : ι → R) :
    (H + diagonal d).det = ∑ s : Finset ι, (∏ i ∈ s, d i) *
      (H.submatrix (Subtype.val : {i // i ∉ s} → ι) Subtype.val).det := by
  let f := (Matrix.detRowAlternating (n := ι) (R := R)).toMultilinearMap
  rw [add_comm]
  change f ((fun i => diagonal d i) + fun i => H i) = _
  rw [f.map_add_univ]
  exact Finset.sum_congr rfl (fun s _ => mixed_principal H d s)

end Char2Symplectic.Hermitian
