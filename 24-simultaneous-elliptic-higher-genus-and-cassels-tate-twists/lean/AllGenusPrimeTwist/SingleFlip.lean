import AllGenusPrimeTwist.OneSurplus

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace AllGenusPrimeTwist.Block
open Matrix Module
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- In adapted bases a rank-one switch replaces a single equation.
The quadratic reciprocity hypothesis excludes a third line. -/
def Exchange (A B : Matrix ι ι F) (i : ι) :=
  (∀ j, j ≠ i → A j = B j) ∧
  ∀ x, (∀ j, j ≠ i → (A *ᵥ x) j = 0) → (A *ᵥ x) i * (B *ᵥ x) i = 0

theorem single_flip (A B : Matrix ι ι F) (i : ι) (he : Exchange A B i)
    (h : nullity A = 0) : nullity B = 1 := by
  have hd := (nullity_zero A).mp h
  have off (x : ι → F) (j : ι) (hj : j ≠ i) : (A *ᵥ x) j = (B *ᵥ x) j :=
    congrArg (fun v => dotProduct v x) (he.1 j hj)
  let f : LinearMap.ker B.mulVecLin →ₗ[F] F :=
    (LinearMap.proj i).comp (A.mulVecLin.comp (LinearMap.ker B.mulVecLin).subtype)
  have hi : Function.Injective f := by
    intro x y eq
    apply Subtype.ext
    apply Matrix.mulVec_injective_of_det_ne_zero hd
    ext j
    by_cases hj : j = i
    · subst j; exact eq
    have hx : B *ᵥ x.val = 0 := x.property
    have hy : B *ᵥ y.val = 0 := y.property
    rw [off _ j hj, off _ j hj, hx, hy]
  have le : nullity B ≤ 1 := by
    simpa [nullity] using LinearMap.finrank_le_finrank_of_injective hi
  have hs : Function.Surjective A.mulVec := by
    rw [Matrix.mulVec_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr hd
  obtain ⟨x,hx⟩ := hs (Pi.single i 1)
  have hn : x ≠ 0 := by
    intro eq
    subst x
    simpa using (congrFun hx i).symm
  have hz : B *ᵥ x = 0 := by
    ext j
    by_cases hj : j = i
    · subst j
      have hh := he.2 x (fun k hk => by rw [hx,Pi.single_eq_of_ne hk])
      simpa [hx] using hh
    rw [← off x j hj,hx,Pi.single_eq_of_ne hj]
    rfl
  have hb : B.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨x,hn,hz⟩
  have : nullity B ≠ 0 := fun ez => (nullity_zero _).mp ez hb
  omega

end AllGenusPrimeTwist.Block
