import ZariskiCancellationCharZeroDimThree.ZczAStableDimension
import ZariskiCancellationCharZeroDimThree.ZczAStableFactors
import ZariskiCancellationCharZeroDimThree.ZczACancellation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A]

/-- Stable affine-line cancellation with any finite number of added variables. -/
theorem aeh_stable_cancellation {r : ℕ}
    (e : MvPolynomial (Fin r) A ≃ₐ[k] MvPolynomial (Fin (1 + r)) k) :
    Nonempty (A ≃ₐ[k] Polynomial k) := by
  let j : A →ₐ[k] MvPolynomial (Fin (1 + r)) k :=
    e.toAlgHom.comp (IsScalarTower.toAlgHom k A (MvPolynomial (Fin r) A))
  have hj : Function.Injective j := e.injective.comp (MvPolynomial.C_injective (Fin r) A)
  have : IsNoetherianRing A := aeh_stable_noetherian e
  have : IsDomain A := hj.isDomain j
  have : UniqueFactorizationMonoid (MvPolynomial (Fin r) A) :=
    e.symm.toRingEquiv.toMulEquiv.uniqueFactorizationMonoid inferInstance
  have : UniqueFactorizationMonoid A := aeh_descend_factorial (Fin r)
  let v := (MvPolynomial.aeval (R := k) (fun _ : Fin (1 + r) => (0 : k))).comp j
  have hd : ringKrullDim A = 1 := by simpa using aeh_stable_dimension e
  have : (RingHom.ker v).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective v (aeh_point_surjective v)
  have hp : (RingHom.ker v).IsPrincipal :=
    UniqueFactorizationMonoid.isPrincipal_of_height_eq_one (aeh_height_one hd _)
  obtain ⟨u, hu, hv, hdiv⟩ := aeh_point_parameter v (aeh_nonzero_maximal hd _) hp
  obtain ⟨E, _⟩ := aeh_bounded_coordinate hj v hu hv (fun a => (hdiv a).mp)
  exact ⟨E⟩

end ZariskiCancellationCharZeroDimThree
