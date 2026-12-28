import ZariskiCancellationCharZeroDimThree.ZczENaturality
import ZariskiCancellationCharZeroDimThree.ZczEInvariants

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree

universe u v
variable {k : Type u} [CommRing k] {A B : Type v} [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B]

def expHorizontal (φ : A →ₐ[k] Polynomial A) :
    Polynomial A →ₐ[k] Polynomial (Polynomial A) :=
  Polynomial.aevalTower (expPoint φ (Polynomial.CAlgHom.comp Polynomial.CAlgHom) Polynomial.X)
    (Polynomial.C Polynomial.X)

theorem expHorizontal_C (φ : A →ₐ[k] Polynomial A) (f : Polynomial A →ₐ[k] B)
    (t : B) (a : A) :
    expPoint (expHorizontal φ) f t (Polynomial.C a) =
      expPoint φ (f.comp Polynomial.CAlgHom) t a := by
  have he : (Polynomial.aevalTower f t).comp Polynomial.CAlgHom = f :=
    AlgHom.ext (Polynomial.aevalTower_C f t)
  let g : A →ₐ[k] Polynomial (Polynomial A) := Polynomial.CAlgHom.comp Polynomial.CAlgHom
  have eq := expPoint_natural φ g (Polynomial.aevalTower f t) Polynomial.X
  unfold g at eq
  rw [← AlgHom.comp_assoc, he, Polynomial.aevalTower_X] at eq
  rw [expPoint, AlgHom.comp_apply, expHorizontal, Polynomial.aevalTower_C]
  exact DFunLike.congr_fun eq a

theorem expHorizontal_X (φ : A →ₐ[k] Polynomial A) (f : Polynomial A →ₐ[k] B)
    (t : B) : expPoint (expHorizontal φ) f t Polynomial.X = f Polynomial.X := by
  rw [expPoint, AlgHom.comp_apply, expHorizontal, Polynomial.aevalTower_X, Polynomial.aevalTower_C]

theorem expHorizontal_comp (φ : A →ₐ[k] Polynomial A) (f : Polynomial A →ₐ[k] B)
    (t : B) : (expPoint (expHorizontal φ) f t).comp Polynomial.CAlgHom =
      expPoint φ (f.comp Polynomial.CAlgHom) t :=
  AlgHom.ext (expHorizontal_C φ f t)

theorem expHorizontal_action {φ : A →ₐ[k] Polynomial A} (h : IsExpMap φ) :
    IsExpMap (expHorizontal φ) := by
  intro R _ _ f
  constructor
  · apply Polynomial.algHom_ext'
    · rw [expHorizontal_comp, expPoint_zero h]
    · exact expHorizontal_X φ f 0
  · intro s t
    apply Polynomial.algHom_ext'
    · rw [expHorizontal_comp, expHorizontal_comp, expHorizontal_comp, expPoint_add h]
    · rw [expHorizontal_X, expHorizontal_X, expHorizontal_X]

theorem expHorizontal_fixed (φ : A →ₐ[k] Polynomial A) (a : A) :
    Polynomial.C a ∈ expFixed (expHorizontal φ) ↔ a ∈ expFixed φ := by
  rw [mem_expFixed_iff_points, mem_expFixed_iff_points]
  constructor
  · intro h R _ _ f t
    have he := h R (Polynomial.aevalTower f 0) t
    have hc : (Polynomial.aevalTower f 0).comp Polynomial.CAlgHom = f :=
      AlgHom.ext (Polynomial.aevalTower_C f 0)
    rw [expHorizontal_C, hc, Polynomial.aevalTower_C] at he
    exact he
  · intro h R _ _ f t
    rw [expHorizontal_C, h]
    rfl

theorem expHorizontal_nonconstant {φ : A →ₐ[k] Polynomial A} (h : φ ≠ Polynomial.CAlgHom) :
    expHorizontal φ ≠ Polynomial.CAlgHom := by
  intro he
  apply h
  apply AlgHom.ext
  intro a
  exact (expHorizontal_fixed φ a).mp (by rw [he]; rfl)

end ZariskiCancellationCharZeroDimThree
