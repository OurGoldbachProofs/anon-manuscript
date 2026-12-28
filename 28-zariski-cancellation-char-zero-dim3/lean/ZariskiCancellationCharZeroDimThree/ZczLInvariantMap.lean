import ZariskiCancellationCharZeroDimThree.ZczLTransport
import ZariskiCancellationCharZeroDimThree.ZczLInvariants

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k A B : Type*} [CommRing k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

theorem image_mem_ML (e : A ≃ₐ[k] B) {a : A} (ha : a ∈ ML k A) : e a ∈ ML k B := by
  apply mem_ML.mpr
  intro D hD
  have h := mem_ML.mp ha (pushLnd e.symm D) (pushLnd_isLND e.symm hD)
  apply e.symm.injective
  rw [map_zero]
  exact h

theorem map_ML (e : A ≃ₐ[k] B) : (ML k A).map e.toAlgHom = ML k B := by
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact image_mem_ML e ha
  · intro hb
    exact ⟨e.symm b, image_mem_ML e.symm hb, e.apply_symm_apply b⟩

noncomputable def mlEquiv (e : A ≃ₐ[k] B) : ML k A ≃ₐ[k] ML k B :=
  ((ML k A).equivMapOfInjective e.toAlgHom e.injective).trans
    (Subalgebra.equivOfEq _ _ (map_ML e))

theorem mlEquiv_apply (e : A ≃ₐ[k] B) (a : ML k A) :
    (mlEquiv e a : B) = e a := rfl

theorem image_mem_derksenSet (e : A ≃ₐ[k] B) {a : A}
    (ha : a ∈ derksenSet k A) : e a ∈ derksenSet k B := by
  obtain ⟨D, hn, hd, h⟩ := ha
  exact ⟨pushLnd e D, pushLnd_ne_zero e hn, pushLnd_isLND e hd,
    by rw [pushLnd_image, h, map_zero]⟩

theorem map_DK (e : A ≃ₐ[k] B) : (DK k A).map e.toAlgHom = DK k B := by
  unfold DK
  rw [AlgHom.map_adjoin]
  congr 1
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact image_mem_derksenSet e ha
  · intro hb
    exact ⟨e.symm b, image_mem_derksenSet e.symm hb, e.apply_symm_apply b⟩

noncomputable def dkEquiv (e : A ≃ₐ[k] B) : DK k A ≃ₐ[k] DK k B :=
  ((DK k A).equivMapOfInjective e.toAlgHom e.injective).trans
    (Subalgebra.equivOfEq _ _ (map_DK e))

theorem dkEquiv_apply (e : A ≃ₐ[k] B) (a : DK k A) :
    (dkEquiv e a : B) = e a := rfl

theorem ML_bot_iff_of_equiv (e : A ≃ₐ[k] B) :
    ML k A = ⊥ ↔ ML k B = ⊥ := by
  rw [← map_ML e, ← Subalgebra.map_injective (f := e.toAlgHom) e.injective |>.eq_iff
    (a := ML k A) (b := ⊥), Algebra.map_bot]

theorem DK_top_iff_of_equiv (e : A ≃ₐ[k] B) :
    DK k A = ⊤ ↔ DK k B = ⊤ := by
  have ht : (⊤ : Subalgebra k A).map e.toAlgHom = ⊤ := by
    apply top_unique
    intro b _
    exact ⟨e.symm b, Algebra.mem_top, e.apply_symm_apply b⟩
  rw [← map_DK e, ← ht]
  exact (Subalgebra.map_injective (f := e.toAlgHom) e.injective).eq_iff.symm

end ZariskiCancellationCharZeroDimThree
