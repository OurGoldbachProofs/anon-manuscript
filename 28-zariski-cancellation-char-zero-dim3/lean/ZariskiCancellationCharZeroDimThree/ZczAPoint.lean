import ZariskiCancellationCharZeroDimThree.ZczAHeight
import ZariskiCancellationCharZeroDimThree.ZczAPrincipal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A]

/-- A rational point of an affine algebra is surjective over its base field. -/
theorem aeh_point_surjective (v : A →ₐ[k] k) : Function.Surjective v := by
  intro c
  exact ⟨algebraMap k A c, (v.commutes c).trans (Algebra.algebraMap_self_apply c)⟩

/-- A nonzero principal point ideal gives a parameter with the full division property. -/
theorem aeh_point_parameter (v : A →ₐ[k] k) (h : RingHom.ker v ≠ ⊥)
    (hp : (RingHom.ker v).IsPrincipal) :
    ∃ u : A, u ≠ 0 ∧ v u = 0 ∧ ∀ a : A, v a = 0 ↔ u ∣ a := by
  let u := Submodule.IsPrincipal.generator (RingHom.ker v)
  have hs : Ideal.span {u} = RingHom.ker v := Ideal.span_singleton_generator _
  refine ⟨u, ?_, ?_, ?_⟩
  · intro hu
    exact h (hs.symm.trans (Ideal.span_singleton_eq_bot.mpr hu))
  · exact RingHom.mem_ker.mp (Submodule.IsPrincipal.generator_mem _)
  · intro a
    rw [← RingHom.mem_ker, ← hs, Ideal.mem_span_singleton]

/-- On a one-dimensional domain with factorial cylinder, every rational point works. -/
theorem aeh_stable_point [IsDomain A] [IsNoetherianRing A] {B : Type*} [CommRing B]
    [IsDomain B] [UniqueFactorizationMonoid B] (e : Polynomial A ≃+* B)
    (hd : ringKrullDim A = 1) (v : A →ₐ[k] k) :
    ∃ u : A, u ≠ 0 ∧ v u = 0 ∧ ∀ a : A, v a = 0 ↔ u ∣ a := by
  have : (RingHom.ker v).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective v (aeh_point_surjective v)
  exact aeh_point_parameter v (aeh_nonzero_maximal hd _)
    (aeh_stable_principal e _ (aeh_height_one hd _))

end ZariskiCancellationCharZeroDimThree
