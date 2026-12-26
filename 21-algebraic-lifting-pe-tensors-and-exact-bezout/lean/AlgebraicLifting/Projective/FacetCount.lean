import AlgebraicLifting.Projective.FacetEvaluation
import AlgebraicLifting.Projective.Classes

/-! # Counting one extra isolated projective point and all its local length -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Projective

open MvPolynomial MixedVolume

namespace Facet
open Intersection Finset
open scoped Pointwise

variable {ι K : Type} [Field K]

theorem affine_proportional {x z : ι → K}
    (h : Proportional (Sum.elim id (label ι)) (affinePoint x) (affinePoint z)) : x = z := by
  funext i
  have he := h (.inr i) (.inl ()) rfl
  simpa [affinePoint] using he

theorem affine_separate {x : ι → K} {y : Unit ⊕ ι → K}
    (hx : ∀ i, x i ≠ 0) (hz : ∃ j, y j = 0) (hn : ∃ j, y j ≠ 0) :
    ¬ Proportional (Sum.elim id (label ι)) (affinePoint x) y := by
  obtain ⟨i,hi⟩ := hz
  obtain ⟨k,hk⟩ := hn
  intro h
  have he := h i k (Subsingleton.elim _ _)
  rw [hi,mul_zero] at he
  have hv : affinePoint x i ≠ 0 := by
    cases i with
    | inl _ => exact one_ne_zero
    | inr j => exact hx j
  exact mul_ne_zero hv hk he

variable [Fintype ι] [DecidableEq ι] {f : ι → MvPolynomial ι K}
  {P : ι → MixedVolume.Poly ι} {d : ι → ℕ}

def ordinary (ι K : Type) [DecidableEq ι] [Field K] : Unit ⊕ ι → K :=
  standardForm (Sum.elim id (label ι)) Sum.inl

theorem affine_length (d : ι → ℕ) {x : ι → K} (hx : IsIsolatedZero f x) :
    IsIsolatedIn (label ι) (completion d f) (affinePoint x) (ordinary ι K) ∧
    projMultiplicity (label ι) (completion d f) (affinePoint x) (ordinary ι K) =
      multiplicity f x := by
  have hk (j : Unit) : Sum.elim id (label ι) (Sum.inl j) = j := rfl
  have hn (j : Unit) : affinePoint x (Sum.inl j) ≠ 0 := one_ne_zero
  have he : affineRows (label ι) Sum.inl (completion d f) = f := by
    funext i
    exact dehom_complete (d i) (f i)
  refine ⟨⟨(standard_open hk _).mpr hn,?_⟩,?_⟩
  · apply (dehom_isolated_iff hk (normal_coordinate hk hn) _).mpr
    change IsIsolatedZero (affineRows (label ι) Sum.inl (completion d f))
      (affineCoordinates (label ι) Sum.inl (affinePoint x))
    rwa [he, affine_coordinates]
  rw [ordinary, projMultiplicity_dehom hk hn, he, affine_coordinates]

/-- Adjoin a point of the coordinate boundary. The correction is the
actual length there. No condition is imposed on other components. -/
theorem boundary_count (hP : ∀ i, (P i).body = (d i : ℝ) • unitSimplex ι)
    (hs : ∀ i, f i ∈ MixedVolume.slice K (P i).body)
    (Z : Finset (ι → K)) (ht : ∀ x ∈ Z, ∀ j, x j ≠ 0)
    (hi : ∀ x ∈ Z, IsIsolatedZero f x)
    {y a : Unit ⊕ ι → K} (hz : ∃ j, y j = 0)
    (hy : IsIsolatedIn (label ι) (completion d f) y a) :
    ((∑ x ∈ Z, multiplicity f x : ℕ) : ℝ) +
      projMultiplicity (label ι) (completion d f) y a ≤ mixedVolume (fun i => (P i).body) := by
  classical
  let F := completion d f
  let t := label ι
  let p : Option Z → Unit ⊕ ι → K := fun s => s.elim y fun z => affinePoint z.val
  let c : Option Z → Unit ⊕ ι → K := fun s => s.elim a fun _ => ordinary ι K
  have hF (i) : BlockHomogeneous (Sum.elim id t) (fun _ => d i) (F i) :=
    homogeneous (hP i) (hs i)
  have hp : ∀ s, IsIsolatedIn t F (p s) (c s) := by
    rintro (_|z)
    · exact hy
    exact (affine_length d (hi _ z.property)).1
  obtain ⟨j,_,hj⟩ := hy.1.nonzero ()
  have hne (z : Z) := affine_separate (ht _ z.property) hz ⟨j,hj⟩
  have hd : ∀ s r, Proportional (Sum.elim id t) (p s) (p r) → s = r := by
    rintro (_|z) (_|u) h
    · rfl
    · change Proportional (Sum.elim id t) y (affinePoint u.val) at h
      exact (hne u (fun i k he => by rw [mul_comm, ← h i k he, mul_comm])).elim
    · exact (hne z h).elim
    exact congrArg some (Subtype.ext (affine_proportional h))
  have hb := projective_family (d := fun i _ => d i) hF p c hp hd
  rw [Fintype.sum_option,add_comm] at hb
  have he (s : Z) : projMultiplicity t F (p (some s)) (c (some s)) =
      multiplicity f s.val := (affine_length d (hi _ s.property)).2
  simp_rw [he] at hb
  rw [← sum_attach Z (multiplicity f), ← Nat.cast_add]
  simp_rw [hP, simplex_dilate, mixedVolume_blocks (label ι) (fun i _ => d i)]
  exact Nat.cast_le.mpr hb

end Facet

end AlgebraicLifting.Projective
