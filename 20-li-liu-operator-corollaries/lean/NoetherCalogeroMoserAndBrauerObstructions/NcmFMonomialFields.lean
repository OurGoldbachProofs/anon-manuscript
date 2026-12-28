import NoetherCalogeroMoserAndBrauerObstructions.NcmFPowerAction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Monomial

noncomputable section

open IntermediateField

variable (k : Type*) [Field k] (m n : ℕ) [NeZero m]

def monomialField (P : Equiv.Perm (Fin n) → (Fin n → k) → Prop) :
    IntermediateField k (ratField k n) :=
  fixedField (Subgroup.closure {σ | ∃ π c, acts k m n σ π c ∧ P π c})

theorem fixed_monomial {ζ : k} (hz : IsPrimitiveRoot ζ m)
    (P : Equiv.Perm (Fin n) → (Fin n → k) → Prop)
    (K : IntermediateField k (ratField k n)) (hK : powerBase k m n ≤ K)
    (hP : ∀ (σ : ratField k n ≃ₐ[k] ratField k n) π c, acts k m n σ π c →
      (σ ∈ K.fixingSubgroup ↔ P π c)) :
    monomialField k m n P = K := by
  have he : {σ | ∃ π c, acts k m n σ π c ∧ P π c} = (K.fixingSubgroup : Set _) := by
    ext σ
    constructor
    · rintro ⟨π,c,h,hp⟩
      exact (hP σ π c h).mpr hp
    · intro h
      obtain ⟨π,c,ha⟩ := powerRecognize k m n hz σ (fixingSubgroup_le hK h)
      exact ⟨π,c,ha,(hP σ π c ha).mp h⟩
  rw [monomialField, he, Subgroup.closure_eq]
  obtain ⟨hfin,hgal⟩ := powerGalois k m n hz K hK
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

/-- Standard split imprimitive reflection group in its monomial representation. -/
def reflectionField (p : ℕ) := monomialField k m n (fun _ c => (∏ i, c i) ^ (m / p) = 1)

/-- The monomial wreath product with the alternating group. -/
def wreathAltField := monomialField k m n (fun π _ => Equiv.Perm.sign π = 1)

omit [NeZero m] in
theorem monomial_product {σ : ratField k n ≃ₐ[k] ratField k n} {π : Equiv.Perm (Fin n)}
    {c : Fin n → k} (h : acts k m n σ π c) :
    σ (Signed.productRoot k n) = algebraMap k _ (∏ i, c i) * Signed.productRoot k n := by
  simp only [Signed.productRoot, map_prod, h.2, Finset.prod_mul_distrib]
  rw [Equiv.prod_comp π (rootVar k n)]

end

end NoetherCalogeroMoserAndBrauerObstructions.Monomial
