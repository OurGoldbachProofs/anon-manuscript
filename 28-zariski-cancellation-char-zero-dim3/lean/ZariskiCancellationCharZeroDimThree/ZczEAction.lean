import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree

universe u v
variable {k : Type u} [CommRing k] {A B : Type v} [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B]

/-- Specialize the parameter at a point with values in a test algebra. -/
def expPoint (φ : A →ₐ[k] Polynomial A) (f : A →ₐ[k] B) (t : B) : A →ₐ[k] B :=
  (Polynomial.aevalTower f t).comp φ

/-- Additive group action in the functor of points. Testing all algebras,
including polynomial rings, retains the full polynomial laws over finite fields. -/
def IsExpMap (φ : A →ₐ[k] Polynomial A) : Prop :=
  ∀ (R : Type v) [CommRing R] [Algebra k R] (f : A →ₐ[k] R),
    expPoint φ f 0 = f ∧ ∀ s t : R, expPoint φ (expPoint φ f s) t = expPoint φ f (s + t)

theorem expPoint_zero {φ : A →ₐ[k] Polynomial A} (h : IsExpMap φ)
    (f : A →ₐ[k] B) : expPoint φ f 0 = f :=
  (h B f).1

theorem expPoint_add {φ : A →ₐ[k] Polynomial A} (h : IsExpMap φ)
    (f : A →ₐ[k] B) (s t : B) :
    expPoint φ (expPoint φ f s) t = expPoint φ f (s + t) :=
  (h B f).2 s t

theorem expPoint_cancel {φ : A →ₐ[k] Polynomial A} (h : IsExpMap φ)
    (f : A →ₐ[k] B) (t : B) : expPoint φ (expPoint φ f t) (-t) = f := by
  rw [expPoint_add h, add_neg_cancel, expPoint_zero h]

/-- Each parameter acts bijectively even on points over nonreduced rings. -/
def expPointEquiv {φ : A →ₐ[k] Polynomial A} (h : IsExpMap φ) (t : B) :
    (A →ₐ[k] B) ≃ (A →ₐ[k] B) where
  toFun f := expPoint φ f t
  invFun f := expPoint φ f (-t)
  left_inv f := expPoint_cancel h f t
  right_inv f := by simpa using expPoint_cancel h f (-t)

theorem expPoint_universal (φ : A →ₐ[k] Polynomial A) :
    expPoint φ Polynomial.CAlgHom Polynomial.X = φ := by
  have h : Polynomial.aevalTower (Polynomial.CAlgHom : A →ₐ[k] Polynomial A) Polynomial.X =
      AlgHom.id k (Polynomial A) := by
    apply Polynomial.algHom_ext'
    · apply AlgHom.ext
      intro a
      exact Polynomial.aevalTower_C _ _ a
    · exact Polynomial.aevalTower_X _ _
  rw [expPoint, h]
  rfl

theorem expMap_injective {φ : A →ₐ[k] Polynomial A} (h : IsExpMap φ) :
    Function.Injective φ := by
  intro a b eq
  have e := congrArg (Polynomial.aevalTower (AlgHom.id k A) 0) eq
  change expPoint φ (AlgHom.id k A) 0 a = expPoint φ (AlgHom.id k A) 0 b at e
  rw [expPoint_zero h] at e
  exact e

theorem constant_isExpMap : IsExpMap (Polynomial.CAlgHom : A →ₐ[k] Polynomial A) := by
  intro R _ _ f
  have h (g : A →ₐ[k] R) (t : R) : expPoint Polynomial.CAlgHom g t = g := by
    exact AlgHom.ext (Polynomial.aevalTower_C g t)
  constructor
  · exact h f 0
  · intro s t
    rw [h, h, h]

end ZariskiCancellationCharZeroDimThree
