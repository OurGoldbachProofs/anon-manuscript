import ZariskiCancellationCharZeroDimThree.ZczENaturality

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

def expTransport (e : A ≃ₐ[k] B) (φ : A →ₐ[k] Polynomial A) : B →ₐ[k] Polynomial B :=
  (expPoint φ (Polynomial.CAlgHom.comp e.toAlgHom) Polynomial.X).comp e.symm.toAlgHom

theorem expTransport_point (e : A ≃ₐ[k] B) (φ : A →ₐ[k] Polynomial A)
    (f : B →ₐ[k] R) (t : R) :
    expPoint (expTransport e φ) f t =
      (expPoint φ (f.comp e.toAlgHom) t).comp e.symm.toAlgHom := by
  have h : (Polynomial.aevalTower f t).comp Polynomial.CAlgHom = f :=
    AlgHom.ext (Polynomial.aevalTower_C f t)
  unfold expTransport
  change (Polynomial.aevalTower f t).comp _ = _
  rw [← AlgHom.comp_assoc, expPoint_natural, ← AlgHom.comp_assoc, h, Polynomial.aevalTower_X]

theorem expTransport_action (e : A ≃ₐ[k] B) {φ : A →ₐ[k] Polynomial A}
    (h : IsExpMap φ) : IsExpMap (expTransport e φ) := by
  intro S _ _ f
  constructor
  · rw [expTransport_point, expPoint_zero h]
    apply AlgHom.ext
    intro x
    simp
  · intro s t
    rw [expTransport_point, expTransport_point, expTransport_point]
    have hc (g : A →ₐ[k] S) : (g.comp e.symm.toAlgHom).comp e.toAlgHom = g := by
      apply AlgHom.ext
      intro x
      simp
    rw [hc, expPoint_add h]

theorem expTransport_fixed (e : A ≃ₐ[k] B) (φ : A →ₐ[k] Polynomial A) (a : A) :
    e a ∈ expFixed (expTransport e φ) ↔ a ∈ expFixed φ := by
  rw [mem_expFixed_iff_points, mem_expFixed_iff_points]
  constructor
  · intro h S _ _ f t
    have hx := h S (f.comp e.symm.toAlgHom) t
    have hc : (f.comp e.symm.toAlgHom).comp e.toAlgHom = f := by
      apply AlgHom.ext
      intro x
      simp
    rw [expTransport_point, hc] at hx
    simpa using hx
  · intro h S _ _ f t
    rw [expTransport_point]
    simpa using h S (f.comp e.toAlgHom) t

theorem expTransport_nonconstant (e : A ≃ₐ[k] B) {φ : A →ₐ[k] Polynomial A}
    (h : φ ≠ Polynomial.CAlgHom) : expTransport e φ ≠ Polynomial.CAlgHom := by
  intro he
  apply h
  apply AlgHom.ext
  intro a
  exact (expTransport_fixed e φ a).mp (by rw [he]; rfl)

end ZariskiCancellationCharZeroDimThree
