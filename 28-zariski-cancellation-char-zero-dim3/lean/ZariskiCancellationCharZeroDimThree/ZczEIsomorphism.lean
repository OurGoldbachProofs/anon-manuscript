import ZariskiCancellationCharZeroDimThree.ZczETransport
import ZariskiCancellationCharZeroDimThree.ZczEInvariants

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree

universe u v
variable {k : Type u} [CommRing k] {A B : Type v} [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B]

theorem ML_exp_image_mem (e : A ≃ₐ[k] B) {x : A} (hx : x ∈ ML_exp k A) :
    e x ∈ ML_exp k B := by
  apply (mem_ML_exp _).mpr
  intro φ h
  apply (expTransport_fixed e.symm φ (e x)).mp
  rw [e.symm_apply_apply]
  exact ML_exp_le_fixed (expTransport_action e.symm h) hx

theorem ML_exp_map (e : A ≃ₐ[k] B) : (ML_exp k A).map e.toAlgHom = ML_exp k B := by
  apply le_antisymm
  · rintro _ ⟨a, ha, rfl⟩
    exact ML_exp_image_mem e ha
  · exact fun b hb => ⟨e.symm b, ML_exp_image_mem e.symm hb, e.apply_symm_apply b⟩

def ML_exp_equiv (e : A ≃ₐ[k] B) : ML_exp k A ≃ₐ[k] ML_exp k B :=
  (e.subalgebraMap _).trans (Subalgebra.equivOfEq _ _ (ML_exp_map e))

theorem expGenerators_image_mem (e : A ≃ₐ[k] B) {x : A} (hx : x ∈ expGenerators k A) :
    e x ∈ expGenerators k B := by
  obtain ⟨φ, h, hn, ha⟩ := hx
  exact ⟨expTransport e φ, expTransport_action e h, expTransport_nonconstant e hn,
    (expTransport_fixed e φ x).mpr ha⟩

theorem expGenerators_image (e : A ≃ₐ[k] B) : e '' expGenerators k A = expGenerators k B := by
  apply Set.Subset.antisymm
  · rintro _ ⟨a, ha, rfl⟩
    exact expGenerators_image_mem e ha
  · exact fun b hb => ⟨e.symm b, expGenerators_image_mem e.symm hb, e.apply_symm_apply b⟩

theorem DK_exp_map (e : A ≃ₐ[k] B) : (DK_exp k A).map e.toAlgHom = DK_exp k B := by
  rw [DK_exp, DK_exp, AlgHom.map_adjoin]
  exact congrArg (Algebra.adjoin k) (expGenerators_image e)

def DK_exp_equiv (e : A ≃ₐ[k] B) : DK_exp k A ≃ₐ[k] DK_exp k B :=
  (e.subalgebraMap _).trans (Subalgebra.equivOfEq _ _ (DK_exp_map e))

theorem ML_exp_bottom_iff (e : A ≃ₐ[k] B) : ML_exp k A = ⊥ ↔ ML_exp k B = ⊥ := by
  have trans {R S : Type v} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
      (f : R ≃ₐ[k] S) (h : ML_exp k R = ⊥) : ML_exp k S = ⊥ := by
    rw [← ML_exp_map f, h, Algebra.map_bot]
  exact ⟨trans e, trans e.symm⟩

theorem DK_exp_top_iff (e : A ≃ₐ[k] B) : DK_exp k A = ⊤ ↔ DK_exp k B = ⊤ := by
  have trans {R S : Type v} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
      (f : R ≃ₐ[k] S) (h : DK_exp k R = ⊤) : DK_exp k S = ⊤ := by
    rw [← DK_exp_map f, h]
    exact top_unique fun y _ => ⟨f.symm y, Set.mem_univ _, f.apply_symm_apply _⟩
  exact ⟨trans e, trans e.symm⟩

end ZariskiCancellationCharZeroDimThree
