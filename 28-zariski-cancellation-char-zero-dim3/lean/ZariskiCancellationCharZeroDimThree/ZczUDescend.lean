import ZariskiCancellationCharZeroDimThree.ZczLBase

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Rees

variable {k A B : Type} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
variable {D : Derivation k A A}

/-- Descend a locally nilpotent derivation to an invariant quotient.
Local nilpotence is inherited from any lift of a given element. -/
theorem descend_lnd (hD : IsLND D) (f : A →ₐ[k] B) (hf : Function.Surjective f)
    (hd : ∀ a, f a = 0 → f (D a) = 0) :
    ∃ E : Derivation k B B, IsLND E ∧ ∀ a, f (D a) = E (f a) := by
  let E := Derivation.liftOfSurjective hf hd
  have he : Function.Semiconj f D E :=
    fun a => (Derivation.liftOfSurjective_apply hf hd a).symm
  refine ⟨E, ?_, he⟩
  intro b
  obtain ⟨a, rfl⟩ := hf b
  obtain ⟨n, hn⟩ := hD a
  exact ⟨n, by rw [← he.iterate_right n a, hn, map_zero]⟩

end ZariskiCancellationCharZeroDimThree.Rees
