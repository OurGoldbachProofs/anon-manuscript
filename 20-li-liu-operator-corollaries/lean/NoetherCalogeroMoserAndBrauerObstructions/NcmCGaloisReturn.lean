import NoetherCalogeroMoserAndBrauerObstructions.NcmCSquareGalois

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Signed

noncomputable section

open IntermediateField

variable (k : Type*) [Field k] (n : ℕ)

theorem galoisReturn (h₂ : (2 : k) ≠ 0)
    (K : IntermediateField k (ratField k n)) (hK : base k n ≤ K) :
    fixedField K.fixingSubgroup = K := by
  obtain ⟨hfin,hgal⟩ := signedGalois k n h₂ K hK
  apply le_antisymm
  · intro x hx
    have h : x ∈ Set.range (algebraMap K (ratField k n)) := by
      rw [IsGalois.mem_range_algebraMap_iff_fixed]
      intro σ
      let f := K.fixingSubgroupEquiv.symm σ
      exact (mem_fixedField_iff _ _).mp hx f.val f.property
    obtain ⟨z,rfl⟩ := h
    exact z.property
  · exact (le_fixedField_iff_le_fixingSubgroup _ _).mpr le_rfl

theorem fixingGenerated (σ : ratField k n ≃ₐ[k] ratField k n)
    (S : Set (ratField k n)) :
    σ ∈ (adjoin k S).fixingSubgroup ↔ ∀ x ∈ S, σ x = x := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun h x hx => h x (subset_adjoin _ _ hx), ?_⟩
  intro h x hx
  induction hx using adjoin_induction with
  | mem t ht => exact h t ht
  | algebraMap t => exact σ.commutes t
  | add t u _ _ ht hu => rw [map_add, ht, hu]
  | inv t _ ht => rw [map_inv₀, ht]
  | mul t u _ _ ht hu => rw [map_mul, ht, hu]

end

end NoetherCalogeroMoserAndBrauerObstructions.Signed
