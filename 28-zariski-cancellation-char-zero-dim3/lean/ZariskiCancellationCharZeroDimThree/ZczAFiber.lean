import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.MvPolynomial.Equiv

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k : Type*} [CommRing k] {A : Type*} [CommRing A] [Algebra k A]
variable {B : Type*} [CommRing B] [Algebra k B]

/-- Restrict a homomorphism of cylindrical coordinate algebras to the zero section. -/
noncomputable def aeh_fiberMap (f : Polynomial A →ₐ[k] Polynomial B) : A →ₐ[k] B :=
  ((Polynomial.aevalTower (AlgHom.id k B) 0).comp f).comp Polynomial.CAlgHom

/-- A homomorphism preserving the zero fiber commutes with restriction to that fiber. -/
theorem aeh_fiber_naturality (f : Polynomial A →ₐ[k] Polynomial B)
    (h : Polynomial.aevalTower (AlgHom.id k B) 0 (f Polynomial.X) = 0) :
    (Polynomial.aevalTower (AlgHom.id k B) 0).comp f =
      (aeh_fiberMap f).comp (Polynomial.aevalTower (AlgHom.id k A) 0) := by
  apply Polynomial.algHom_ext'
  · apply AlgHom.ext
    intro a
    simp only [AlgHom.comp_apply, Polynomial.CAlgHom_apply, Polynomial.aevalTower_C,
      AlgHom.id_apply]
    rfl
  · simp only [AlgHom.comp_apply, Polynomial.aevalTower_X, map_zero, h]

theorem aeh_fiber_comp (f : Polynomial A →ₐ[k] Polynomial B)
    (g : Polynomial B →ₐ[k] Polynomial A)
    (hf : Polynomial.aevalTower (AlgHom.id k B) 0 (f Polynomial.X) = 0)
    (hfg : f.comp g = AlgHom.id k (Polynomial B)) :
    (aeh_fiberMap f).comp (aeh_fiberMap g) = AlgHom.id k B := by
  apply AlgHom.ext
  intro b
  have h := DFunLike.congr_fun (aeh_fiber_naturality f hf) (g (Polynomial.C b))
  have h' := DFunLike.congr_fun hfg (Polynomial.C b)
  simp only [AlgHom.comp_apply, AlgHom.id_apply] at h'
  simp only [AlgHom.comp_apply, h', Polynomial.aevalTower_C, AlgHom.id_apply] at h
  exact h.symm

end ZariskiCancellationCharZeroDimThree
