import ZariskiCancellationCharZeroDimThree.ZczADimension
import ZariskiCancellationCharZeroDimThree.ZczAPoint
import ZariskiCancellationCharZeroDimThree.ZczAParameter

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A]

/-- A pointed and degree-bounded form of cancellation for the affine line. -/
theorem aeh_pointed_cancellation (e : Polynomial A ≃ₐ[k] MvPolynomial (Fin 2) k)
    (v : A →ₐ[k] k) :
    ∃ u : A, v u = 0 ∧ ∃ E : A ≃ₐ[k] Polynomial k, E u = Polynomial.X ∧
      (∀ p, E.symm p = Polynomial.aeval u p) ∧
      ∀ a, (E a).natDegree ≤ (aeh_embedding e a).totalDegree := by
  have : IsDomain A := aeh_domain e
  have : IsNoetherianRing A := aeh_noetherian e
  have hd : ringKrullDim A = 1 := by simpa using aeh_dimension (n := 1) e
  obtain ⟨u, hu, hv, hdiv⟩ := aeh_stable_point e.toRingEquiv hd v
  exact ⟨u, hv, aeh_bounded_coordinate (aeh_embedding_injective e) v hu hv
    (fun a => (hdiv a).mp)⟩

/-- Abhyankar–Eakin–Heinzer cancellation for the affine line over any field.
No domain, finiteness, infinitude or perfection hypothesis is required. -/
theorem aeh_cancellation (e : Polynomial A ≃ₐ[k] MvPolynomial (Fin 2) k) :
    Nonempty (A ≃ₐ[k] Polynomial k) := by
  let v := (MvPolynomial.aeval (R := k) (fun _ : Fin 2 => (0 : k))).comp (aeh_embedding e)
  obtain ⟨_, _, E, _⟩ := aeh_pointed_cancellation e v
  exact ⟨E⟩

/-- The equivalence itself, obtained by choosing the origin of the affine plane. -/
noncomputable def aeh_equiv (e : Polynomial A ≃ₐ[k] MvPolynomial (Fin 2) k) :
    A ≃ₐ[k] Polynomial k :=
  Classical.choice (aeh_cancellation e)

end ZariskiCancellationCharZeroDimThree
