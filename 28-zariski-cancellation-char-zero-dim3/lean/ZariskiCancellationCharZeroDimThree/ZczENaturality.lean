import ZariskiCancellationCharZeroDimThree.ZczEFixed

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree

universe u v
variable {k : Type u} [CommRing k] {A B : Type v} [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B]

variable {R : Type v} [CommRing R] [Algebra k R]

/-- Scalar extension commutes with the action on points. -/
theorem expPoint_natural (φ : A →ₐ[k] Polynomial A) (f : A →ₐ[k] B)
    (g : B →ₐ[k] R) (t : B) :
    g.comp (expPoint φ f t) = expPoint φ (g.comp f) (g t) := by
  have h : g.comp (Polynomial.aevalTower f t) =
      Polynomial.aevalTower (g.comp f) (g t) := by
    apply Polynomial.algHom_ext'
    · apply AlgHom.ext
      intro x
      change g (Polynomial.aevalTower f t (Polynomial.C x)) =
        Polynomial.aevalTower (g.comp f) (g t) (Polynomial.C x)
      rw [Polynomial.aevalTower_C, Polynomial.aevalTower_C]
      rfl
    · rw [AlgHom.comp_apply, Polynomial.aevalTower_X, Polynomial.aevalTower_X]
  rw [expPoint, expPoint, ← AlgHom.comp_assoc, h]

/-- Translation at an element of the base acts by an algebra automorphism. -/
def expShift {φ : A →ₐ[k] Polynomial A} (h : IsExpMap φ) (t : k) : A ≃ₐ[k] A :=
  let f := AlgHom.id k A
  let shift := fun s : k => expPoint φ f (algebraMap k A s)
  have add (s u : k) : (shift s).comp (shift u) = shift (s + u) := by
    unfold shift
    rw [expPoint_natural, AlgHom.commutes, map_add]
    exact expPoint_add h f _ _
  have zero : shift 0 = f := by unfold shift; rw [map_zero, expPoint_zero h]
  AlgEquiv.ofAlgHom (shift t) (shift (-t)) (by rw [add, add_neg_cancel, zero])
    (by rw [add, neg_add_cancel, zero])

theorem expShift_fixed {φ : A →ₐ[k] Polynomial A} (h : IsExpMap φ) (t : k)
    {x : A} (hx : x ∈ expFixed φ) : expShift h t x = x :=
  expFixed_eval hx (AlgHom.id k A) (algebraMap k A t)

end ZariskiCancellationCharZeroDimThree
