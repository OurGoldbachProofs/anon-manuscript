import ZariskiCancellationCharZeroDimThree.ZczACoordinate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k : Type*} [CommRing k] {A B : Type*} [CommRing A] [CommRing B]
variable [Algebra k A] [Algebra k B]

/-- A unit leading coefficient in the distinguished variable permits elimination,
even if the offset depends arbitrarily on the other variables. -/
noncomputable def aeh_affine_fiber (f : Polynomial A ≃ₐ[k] Polynomial B)
    (a b : B) (ha : IsUnit a)
    (h : f Polynomial.X = Polynomial.C a * Polynomial.X + Polynomial.C b) :
    A ≃ₐ[k] B := by
  letI := ha.invertible
  let g := (Polynomial.algEquivCMulXAddC a b).restrictScalars k
  refine aeh_restrict_fixed (f.trans g.symm) ?_
  rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_eq, h]
  change _ = Polynomial.algEquivCMulXAddC a b Polynomial.X
  rw [Polynomial.algEquivCMulXAddC_apply, Polynomial.aeval_X]

/-- No change of ambient coordinates can expose such a linear variable on
a cylinder giving a failure of cancellation. -/
theorem aeh_no_affine_fiber {n : ℕ}
    (e : Polynomial A ≃ₐ[k] MvPolynomial (Fin (n + 1)) k)
    (hn : ¬ Nonempty (A ≃ₐ[k] MvPolynomial (Fin n) k))
    (F : MvPolynomial (Fin (n + 1)) k ≃ₐ[k] MvPolynomial (Fin (n + 1)) k)
    (a b : MvPolynomial (Fin n) k) (ha : IsUnit a) :
    MvPolynomial.finSuccEquiv k n (F (e Polynomial.X)) ≠
      Polynomial.C a * Polynomial.X + Polynomial.C b := by
  intro h
  exact hn ⟨aeh_affine_fiber ((e.trans F).trans (MvPolynomial.finSuccEquiv k n)) a b ha h⟩

end ZariskiCancellationCharZeroDimThree
