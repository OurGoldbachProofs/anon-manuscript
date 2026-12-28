import ZariskiCancellationCharZeroDimThree.ZczARestriction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k : Type*} [CommRing k] {A : Type*} [CommRing A] [Algebra k A]
variable {n : ℕ}

/-- For a given cylinder, cancellation is equivalent to rectifying its distinguished
coordinate by a polynomial automorphism of the ambient affine space. -/
theorem aeh_coordinate_iff (e : Polynomial A ≃ₐ[k] MvPolynomial (Fin (n + 1)) k) :
    Nonempty (A ≃ₐ[k] MvPolynomial (Fin n) k) ↔
      ∃ F : MvPolynomial (Fin (n + 1)) k ≃ₐ[k] MvPolynomial (Fin (n + 1)) k,
        F (e Polynomial.X) = MvPolynomial.X 0 := by
  constructor
  · rintro ⟨u⟩
    refine ⟨(e.symm.trans (Polynomial.mapAlgEquiv u)).trans
      (MvPolynomial.finSuccEquiv k n).symm, ?_⟩
    simp only [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
    rw [AlgEquiv.symm_apply_eq, MvPolynomial.finSuccEquiv_X_zero]
    exact Polynomial.map_X u.toRingEquiv.toRingHom
  · rintro ⟨F, hF⟩
    refine ⟨aeh_restrict_fixed ((e.trans F).trans (MvPolynomial.finSuccEquiv k n)) ?_⟩
    rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, hF, MvPolynomial.finSuccEquiv_X_zero]

/-- The exact obstruction for a proposed three-dimensional counterexample. -/
theorem aeh_threefold_obstruction (e : Polynomial A ≃ₐ[k] MvPolynomial (Fin 4) k) :
    (¬ Nonempty (A ≃ₐ[k] MvPolynomial (Fin 3) k)) ↔
      ∀ F : MvPolynomial (Fin 4) k ≃ₐ[k] MvPolynomial (Fin 4) k,
        F (e Polynomial.X) ≠ MvPolynomial.X 0 := by
  rw [aeh_coordinate_iff (n := 3) e, not_exists]

end ZariskiCancellationCharZeroDimThree
