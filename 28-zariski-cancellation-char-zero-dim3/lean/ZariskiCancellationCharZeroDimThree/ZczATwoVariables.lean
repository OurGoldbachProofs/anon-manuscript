import ZariskiCancellationCharZeroDimThree.ZczAStableCancellation
import ZariskiCancellationCharZeroDimThree.ZczABinaryFiber

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

/-- If A splits off two variables and its cylinder is affine 4-space,
the residual curve cancels by stable affine-line cancellation. -/
theorem aeh_hidden_curve {B : Type*} [CommRing B] [Algebra k B]
    (e : Polynomial A ≃ₐ[k] MvPolynomial (Fin 4) k)
    (g : A ≃ₐ[k] MvPolynomial (Fin 2) B) :
    Nonempty (A ≃ₐ[k] MvPolynomial (Fin 3) k) := by
  let u : MvPolynomial (Fin 3) B ≃ₐ[k] MvPolynomial (Fin 4) k :=
    (((MvPolynomial.finSuccEquiv B 2).restrictScalars k).trans
      (Polynomial.mapAlgEquiv g.symm)).trans e
  obtain ⟨v⟩ := aeh_stable_cancellation (r := 3) u
  let w := v.trans (MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm
  let j := g.trans (MvPolynomial.mapAlgEquiv (Fin 2) w)
  exact ⟨(j.trans (MvPolynomial.sumAlgEquiv k (Fin 2) (Fin 1)).symm).trans
    (MvPolynomial.renameEquiv k finSumFinEquiv)⟩

/-- Exact three-dimensional exclusion. If the distinguished cylinder parameter
can be written in only two variables after any change of the four coordinates,
the base is polynomial. The base field can have any characteristic. -/
theorem aeh_two_variables
    (e : Polynomial A ≃ₐ[k] MvPolynomial (Fin 4) k)
    (u : MvPolynomial (Fin 4) k ≃ₐ[k] MvPolynomial (Fin 2) (MvPolynomial (Fin 2) k))
    (f : MvPolynomial (Fin 2) k) (h : u (e Polynomial.X) = MvPolynomial.C f) :
    Nonempty (A ≃ₐ[k] MvPolynomial (Fin 3) k) :=
  aeh_hidden_curve e (aeh_cut_coefficients (e.trans u) f h)

end ZariskiCancellationCharZeroDimThree
