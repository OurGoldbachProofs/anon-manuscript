import NoetherCalogeroMoserAndBrauerObstructions.NcmDivisor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section
open Associates
open scoped Classical
variable {A : Type*} [CommRing A]

theorem label_exists (i : PrimeLabel A) : ∃ p : A, ∃ h : Irreducible p, i = primeLabel h := by
  obtain ⟨v,h⟩ := i
  obtain ⟨p,rfl⟩ := mk_surjective v
  exact ⟨p, irreducible_mk.mp h, rfl⟩

def mapLabel (f : A ≃+* A) (i : PrimeLabel A) : PrimeLabel A :=
  ⟨Associates.map f.toMonoidHom i.val, by
    obtain ⟨a,h,rfl⟩ := label_exists i
    exact irreducible_mk.mpr ((MulEquiv.irreducible_iff f).mpr h)⟩

theorem label_apply (f : A ≃+* A) {p : A} (h : Irreducible p) :
    mapLabel f (primeLabel h) = primeLabel ((MulEquiv.irreducible_iff f).mpr h) := rfl

def labelEquiv (f : A ≃+* A) : PrimeLabel A ≃ PrimeLabel A where
  toFun := mapLabel f
  invFun := mapLabel f.symm
  left_inv i := by
    obtain ⟨p,h,rfl⟩ := label_exists i
    apply Subtype.ext
    change Associates.mk (f.symm (f p)) = Associates.mk p
    rw [RingEquiv.symm_apply_apply]
  right_inv i := by
    obtain ⟨p,h,rfl⟩ := label_exists i
    apply Subtype.ext
    change Associates.mk (f (f.symm p)) = Associates.mk p
    rw [RingEquiv.apply_symm_apply]

end

end NoetherCalogeroMoserAndBrauerObstructions
