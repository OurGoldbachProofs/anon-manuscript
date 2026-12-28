import ZariskiCancellationCharZeroDimThree.ZczIInterpolate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Asanuma

noncomputable section

variable {k A B : Type} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- Extend a family on coefficients by leaving the parameter unchanged. -/
def along (G : A →ₐ[k] Polynomial B) : Polynomial A →ₐ[k] Polynomial B :=
  Polynomial.aevalTower G Polynomial.X

theorem fiber_along (G : A →ₐ[k] Polynomial B) (t : k) (p : Polynomial A) :
    fiber B t (along G p) = fiber B t (G (fiber A t p)) := by
  have e : (fiber B t).comp (along G) = ((fiber B t).comp G).comp (fiber A t) := by
    apply Polynomial.algHom_ext'
    · apply AlgHom.ext
      intro a
      change fiber B t (Polynomial.aevalTower G Polynomial.X (Polynomial.C a)) =
        fiber B t (G (fiber A t (Polynomial.C a)))
      rw [Polynomial.aevalTower_C, fiber_C]
    · rw [AlgHom.comp_apply, along, Polynomial.aevalTower_X, fiber_X, AlgHom.comp_apply,
        fiber_X, AlgHom.commutes]
  exact DFunLike.congr_fun e p

/-- The inner indeterminate is the action parameter and the outer
indeterminate varies in the family. -/
def onCylinder (H : A →ₐ[k] Polynomial (Polynomial A)) :
    Polynomial A →ₐ[k] Polynomial (Polynomial A) :=
  Polynomial.aevalTower H (Polynomial.C Polynomial.X)

def member (H : A →ₐ[k] Polynomial (Polynomial A)) (t : k) : A →ₐ[k] Polynomial A :=
  (fiber (Polynomial A) t).comp H

theorem fiber_onCylinder (H : A →ₐ[k] Polynomial (Polynomial A)) (t : k) :
    (fiber (Polynomial A) t).comp (onCylinder H) =
      Polynomial.aevalTower (member H t) Polynomial.X := by
  apply Polynomial.algHom_ext'
  · apply AlgHom.ext
    intro a
    change fiber (Polynomial A) t
      (Polynomial.aevalTower H (Polynomial.C Polynomial.X) (Polynomial.C a)) =
      Polynomial.aevalTower (member H t) Polynomial.X (Polynomial.C a)
    rw [Polynomial.aevalTower_C, Polynomial.aevalTower_C]
    rfl
  · rw [AlgHom.comp_apply, onCylinder, Polynomial.aevalTower_X,
      Polynomial.aevalTower_X, fiber_C]

theorem fiber_double (H : A →ₐ[k] Polynomial (Polynomial A)) (t : k) (a : A) :
    fiber (Polynomial A) t (along (onCylinder H) (H a)) =
      expPoint (member H t) (member H t) Polynomial.X a := by
  rw [fiber_along]
  exact DFunLike.congr_fun (fiber_onCylinder H t) (member H t a)

theorem fiber_origin (H : A →ₐ[k] Polynomial (Polynomial A)) (t : k) (a : A) :
    fiber A t (along (Polynomial.CAlgHom.comp (fiber A (0 : k))) (H a)) =
      (member H t a).eval 0 := by
  rw [fiber_along, AlgHom.comp_apply]
  change fiber A t (Polynomial.C (fiber A (0 : k) (member H t a))) = _
  rw [fiber_C, fiber_zero]

end

end ZariskiCancellationCharZeroDimThree.Asanuma
