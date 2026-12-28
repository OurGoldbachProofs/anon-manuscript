import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Polynomial.UniqueFactorization

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {A B : Type*} [CommRing A] [CommRing B]

/-- Principal generation passes through polynomial extension and evaluation at zero. -/
theorem aeh_descend_principal (I : Ideal A)
    (h : (I.map Polynomial.C).IsPrincipal) : I.IsPrincipal := by
  have he := h.map_ringHom (Polynomial.evalRingHom (0 : A))
  have hc : (Polynomial.evalRingHom (0 : A)).comp Polynomial.C = RingHom.id A := by
    ext a
    exact Polynomial.eval_C
  rwa [Ideal.map_map, hc, Ideal.map_id] at he

/-- A height-one prime ideal in a ring isomorphic to a factorial domain is principal. -/
theorem aeh_transport_principal [IsDomain B] [UniqueFactorizationMonoid B]
    (e : A ≃+* B) (I : Ideal A) [I.IsPrime] (h : I.height = 1) : I.IsPrincipal := by
  have : (I.map e).IsPrime := Ideal.map_isPrime_of_equiv e
  have hp : (I.map e).IsPrincipal :=
    UniqueFactorizationMonoid.isPrincipal_of_height_eq_one ((e.height_map I).trans h)
  have hq := hp.map_ringHom e.symm
  rwa [Ideal.map_symm, Ideal.comap_map_of_bijective _ e.bijective] at hq

/-- It suffices for the cylinder to be factorial. -/
theorem aeh_stable_principal [IsNoetherianRing A] [IsDomain B] [UniqueFactorizationMonoid B]
    (e : Polynomial A ≃+* B) (I : Ideal A) [I.IsMaximal] (h : I.height = 1) :
    I.IsPrincipal :=
  aeh_descend_principal I (aeh_transport_principal e _ ((Polynomial.height_map_C I).trans h))

end ZariskiCancellationCharZeroDimThree
