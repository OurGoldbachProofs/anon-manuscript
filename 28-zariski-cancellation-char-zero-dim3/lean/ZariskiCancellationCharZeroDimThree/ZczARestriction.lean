import ZariskiCancellationCharZeroDimThree.ZczAFiber

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k : Type*} [CommRing k] {A : Type*} [CommRing A] [Algebra k A]
variable {B : Type*} [CommRing B] [Algebra k B]

/-- A cylindrical equivalence descends if it and its inverse preserve the zero fiber. -/
noncomputable def aeh_restrict (f : Polynomial A ≃ₐ[k] Polynomial B)
    (h : Polynomial.aevalTower (AlgHom.id k B) 0 (f Polynomial.X) = 0)
    (h' : Polynomial.aevalTower (AlgHom.id k A) 0 (f.symm Polynomial.X) = 0) :
    A ≃ₐ[k] B :=
  AlgEquiv.ofAlgHom (aeh_fiberMap f.toAlgHom) (aeh_fiberMap f.symm.toAlgHom)
    (aeh_fiber_comp _ _ h (AlgHom.ext f.apply_symm_apply))
    (aeh_fiber_comp _ _ h' (AlgHom.ext f.symm_apply_apply))

/-- In particular, fixing the added indeterminate suffices. -/
noncomputable def aeh_restrict_fixed (f : Polynomial A ≃ₐ[k] Polynomial B)
    (h : f Polynomial.X = Polynomial.X) : A ≃ₐ[k] B :=
  aeh_restrict f
    (by rw [h, Polynomial.aevalTower_X])
    (by rw [f.symm_apply_eq.mpr h.symm, Polynomial.aevalTower_X])

end ZariskiCancellationCharZeroDimThree
