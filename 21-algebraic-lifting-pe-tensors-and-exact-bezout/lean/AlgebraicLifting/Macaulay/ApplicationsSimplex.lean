import AlgebraicLifting.Macaulay.Applications

/-! The coordinate resultants detect all faces of a simplex-supported system in arbitrary dimension. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Macaulay

open MvPolynomial MixedVolume Projective Projective.Facet ProjectiveEq Intersection

open scoped Pointwise
variable {ι K : Type} [Fintype ι] [Field K] {d : ι → ℕ}
  {P : ι → MixedVolume.Poly ι} {f : ι → MvPolynomial ι K}

/-- There is one equation for each affine coordinate and one extra linear
equation. The latter ranges over all coordinates, including infinity. -/
def coordinateResultant (hd : ∀ i, 0 < d i) (f : ι → MvPolynomial ι K) (j : Unit ⊕ ι) : K :=
  augmentedResultant hd (completion d f) (X j)

variable [DecidableEq ι]

variable [IsAlgClosed K]

theorem coordinateResultant_iff (hd : ∀ i, 0 < d i)
    (hP : ∀ i, (P i).body = (d i : ℝ) • unitSimplex ι)
    (hs : ∀ i, f i ∈ MixedVolume.slice K (P i).body) (j : Unit ⊕ ι) :
    coordinateResultant hd f j = 0 ↔
      ∃ y, y j = 0 ∧ (∃ i, y i ≠ 0) ∧ ∀ i, eval y (completion d f i) = 0 := by
  have hf (i) : (completion d f i).IsHomogeneous (d i) :=
    (unit_homogeneous _).mp (Facet.homogeneous (hP i) (hs i))
  rw [coordinateResultant,augmented_iff hd hf (isHomogeneous_X _ _)]
  constructor
  · rintro ⟨x,hx,hz⟩
    have hj : eval x (X j) = 0 := hz (.inl ())
    rw [eval_X] at hj
    exact ⟨x,hj,Function.ne_iff.mp hx,fun i => hz (.inr i)⟩
  rintro ⟨y,hj,hy,hz⟩
  refine ⟨y,Function.ne_iff.mpr hy,?_⟩
  rintro (u|i)
  · exact (eval_X _).trans hj
  exact hz i

theorem bernstein_iff_coordinate_resultants (hd : ∀ i, 0 < d i)
    (hP : ∀ i, (P i).body = (d i : ℝ) • unitSimplex ι)
    (hs : ∀ i, f i ∈ MixedVolume.slice K (P i).body) :
    BernsteinCondition P f ↔ ∀ j, coordinateResultant hd f j ≠ 0 := by
  constructor
  · intro h j hj
    obtain ⟨y,hy,hn,hz⟩ := (coordinateResultant_iff hd hP hs j).mp hj
    exact (bad_iff_boundary hP hs).mpr ⟨y,⟨j,hy⟩,hn,hz⟩ h
  intro h
  by_contra ha
  obtain ⟨y,⟨i,hi⟩,hn,hz⟩ := (bad_iff_boundary hP hs).mp ha
  exact h i ((coordinateResultant_iff hd hP hs i).mpr ⟨y,hi,hn,hz⟩)

theorem simplex_count_from_resultants (hd : ∀ i, 0 < d i)
    (hP : ∀ i, (P i).body = (d i : ℝ) • unitSimplex ι)
    (hs : ∀ i, f i ∈ MixedVolume.slice K (P i).body)
    (hr : ∀ j, coordinateResultant hd f j ≠ 0) :
    ∃ Z : Finset (ι → K), (∀ x, x ∈ Z ↔ TorusZero f x) ∧
      (∀ x ∈ Z, IsIsolatedZero f x) ∧
      (∑ x ∈ Z, MixedVolume.multiplicity f x) = ∏ i, d i := by
  obtain ⟨Z,hz,hi,he⟩ := bernstein P f hs
    ((bernstein_iff_coordinate_resultants hd hP hs).mpr hr)
  refine ⟨Z,hz,hi,?_⟩
  simp_rw [hP,mixedVolume_dilated_simplex] at he
  exact_mod_cast he

end AlgebraicLifting.Macaulay
