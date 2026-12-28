import ZariskiCancellationCharZeroDimThree.ZczIFamily
import ZariskiCancellationCharZeroDimThree.ZczIPrincipal
import ZariskiCancellationCharZeroDimThree.ZczIScale

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Asanuma

noncomputable section

variable {k A : Type} [Field k] [Infinite k] [CommRing A] [Algebra k A] [IsDomain A]

/-- The involution identity descends through polynomial specialization. -/
theorem member_involution (H : A →ₐ[k] Polynomial (Polynomial A))
    (h : ∀ u : kˣ, expPoint (member H (u : k)) (member H (u : k)) Polynomial.X =
      Polynomial.CAlgHom) (t : k) :
    expPoint (member H t) (member H t) Polynomial.X = Polynomial.CAlgHom := by
  apply AlgHom.ext
  intro a
  have he : along (onCylinder H) (H a) = Polynomial.C (Polynomial.C a) := by
    apply punctured_ext (k := k)
    intro u
    rw [← fiber_eval, fiber_double, h u, Polynomial.eval_C]
    rfl
  rw [← fiber_double, he, fiber_C]
  rfl

theorem member_origin (H : A →ₐ[k] Polynomial (Polynomial A))
    (h : ∀ (u : kˣ) a, (member H (u : k) a).eval 0 = a) (t : k) (a : A) :
    (member H t a).eval 0 = a := by
  have he : along (Polynomial.CAlgHom.comp (fiber A (0 : k))) (H a) = Polynomial.C a := by
    apply punctured_ext (k := k)
    intro u
    rw [← fiber_eval, fiber_origin, h u, Polynomial.eval_C]
  rw [← fiber_origin, he, fiber_C]

/-- Specialize a family of pointed involutions on the punctured line.
The special member fixes every constant whose ideal it preserves. -/
theorem specialize_involution (F : kˣ → A →ₐ[k] Polynomial A)
    (h : ∀ u, expPoint (F u) (F u) Polynomial.X = Polynomial.CAlgHom)
    (h0 : ∀ u a, (F u a).eval 0 = a)
    (H : A → Polynomial (Polynomial A))
    (hH : ∀ (u : kˣ) a, (H a).eval (algebraMap k (Polynomial A) (u : k)) = F u a) :
    ∃ f : A →ₐ[k] Polynomial A, (∀ a, f a = (H a).eval 0) ∧
      (∀ a, (f a).eval 0 = a) ∧ (∀ a, Polynomial.C a ∣ f a → f a = Polynomial.C a) := by
  let G := interpolant F H hH
  have hu (u : kˣ) : member G (u : k) = F u := AlgHom.ext (hH u)
  have hi := member_involution G (fun u => by rw [hu]; exact h u) 0
  have he := member_origin G (fun u a => by rw [hu]; exact h0 u a) 0
  exact ⟨member G 0, fun a => fiber_zero (k := k) (H a), he, involution_principal hi he⟩

end

end ZariskiCancellationCharZeroDimThree.Asanuma
