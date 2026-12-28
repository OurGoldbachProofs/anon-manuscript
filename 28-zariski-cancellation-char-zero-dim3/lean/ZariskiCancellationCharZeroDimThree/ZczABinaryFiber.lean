import Mathlib.RingTheory.Polynomial.Quotient

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k A B σ : Type*} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

/-- If the cylinder parameter is in a coefficient subring, cutting it out
commutes with adjoining all remaining variables. -/
noncomputable def aeh_cut_coefficients
    (e : Polynomial A ≃ₐ[k] MvPolynomial σ B) (f : B)
    (h : e Polynomial.X = MvPolynomial.C f) :
    A ≃ₐ[k] MvPolynomial σ (B ⧸ Ideal.span {f}) := by
  let I : Ideal (Polynomial A) := Ideal.span {Polynomial.X - Polynomial.C 0}
  let J : Ideal (MvPolynomial σ B) := (Ideal.span {f}).map MvPolynomial.C
  have hIJ : J = Ideal.map e.toRingEquiv.toRingHom I := by
    simp [I, J, Ideal.map_span, h]
  let l : (Polynomial A ⧸ I) ≃ₐ[k] A :=
    (Polynomial.quotientSpanXSubCAlgEquiv (0 : A)).restrictScalars k
  let r : MvPolynomial σ (B ⧸ Ideal.span {f}) ≃ₐ[k] (MvPolynomial σ B ⧸ J) :=
    (MvPolynomial.quotientEquivQuotientMvPolynomial (σ := σ) (Ideal.span {f})).restrictScalars k
  exact (l.symm.trans (Ideal.quotientEquivAlg I J e hIJ)).trans r.symm

end ZariskiCancellationCharZeroDimThree
