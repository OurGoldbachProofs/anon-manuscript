import ZariskiCancellationCharZeroDimThree.ZczLBase

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k A B : Type*} [CommRing k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- Reparametrize a derivation by an isomorphism of its ambient algebra. -/
def pushLnd (e : A ≃ₐ[k] B) (D : Derivation k A A) : Derivation k B B :=
  Derivation.mk' (e.toLinearMap.comp (D.toLinearMap.comp e.symm.toLinearMap)) (by
    intro a b
    change e (D (e.symm (a * b))) = a • e (D (e.symm b)) + b • e (D (e.symm a))
    simp [smul_eq_mul])

theorem pushLnd_apply (e : A ≃ₐ[k] B) (D : Derivation k A A) (b : B) :
    pushLnd e D b = e (D (e.symm b)) := rfl

theorem pushLnd_image (e : A ≃ₐ[k] B) (D : Derivation k A A) (a : A) :
    pushLnd e D (e a) = e (D a) := by
  rw [pushLnd_apply, AlgEquiv.symm_apply_apply]

theorem pushLnd_symm (e : A ≃ₐ[k] B) (D : Derivation k A A) :
    pushLnd e.symm (pushLnd e D) = D := by
  apply Derivation.ext
  intro a
  rw [pushLnd_apply, AlgEquiv.symm_symm, pushLnd_image, AlgEquiv.symm_apply_apply]

theorem pushLnd_ne_zero (e : A ≃ₐ[k] B) {D : Derivation k A A} (h : D ≠ 0) :
    pushLnd e D ≠ 0 := by
  intro hz
  apply h
  rw [← pushLnd_symm e D, hz]
  apply Derivation.ext
  intro a
  change e.symm 0 = 0
  exact map_zero _

theorem pushLnd_iterate (e : A ≃ₐ[k] B) (D : Derivation k A A) (a : A) (n : ℕ) :
    (pushLnd e D)^[n] (e a) = e ((D^[n]) a) := by
  have hc : Function.Semiconj e D (pushLnd e D) := fun x => (pushLnd_image e D x).symm
  exact (hc.iterate_right n a).symm

theorem pushLnd_isLND (e : A ≃ₐ[k] B) {D : Derivation k A A} (h : IsLND D) :
    IsLND (pushLnd e D) := by
  intro b
  obtain ⟨a, rfl⟩ := e.surjective b
  obtain ⟨n, hn⟩ := h a
  exact ⟨n, by rw [pushLnd_iterate, hn, map_zero]⟩

theorem pushLnd_map_kernel (e : A ≃ₐ[k] B) (D : Derivation k A A) :
    (lndKer D).map e.toAlgHom = lndKer (pushLnd e D) := by
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    change pushLnd e D (e a) = 0
    rw [pushLnd_image, (mem_lndKer D a).mp ha, map_zero]
  · intro hb
    refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
    apply (mem_lndKer D _).mpr
    apply e.injective
    rw [map_zero]
    exact hb

end ZariskiCancellationCharZeroDimThree
