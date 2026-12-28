import NoetherCalogeroMoserAndBrauerObstructions.NcmCGeneration
import NoetherCalogeroMoserAndBrauerObstructions.NcmCProjector

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Cyclic

open IntermediateField

variable {n : ℕ} [NeZero n] {k E : Type*} [Field k] [Field E] [Algebra k E]
variable {x : Fin n → E} {σ : E ≃ₐ[k] E}

theorem parameterFixing {a : k} (ha : IsPrimitiveRoot a n)
    (hr : ∀ i : Fin n, σ (x i) = x (i - 1)) :
    σ ∈ (adjoin k (Set.range (parameters (frequency (algebraMap k E a) x)))).fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro v hv
  induction hv using adjoin_induction with
  | mem t ht =>
    obtain ⟨j,rfl⟩ := ht
    exact rotateParameters (ha.map_of_injective (algebraMap k E).injective)
      (σ.commutes a) hr j
  | algebraMap t => exact σ.commutes t
  | add t u _ _ ht hu => rw [map_add, ht, hu]
  | inv t _ ht => rw [map_inv₀, ht]
  | mul t u _ _ ht hu => rw [map_mul, ht, hu]

/-- Exact cyclic fixed field, computed by orbit projection onto weight zero. -/
theorem cyclicFieldFormula {a : k} (ha : IsPrimitiveRoot a n)
    (hr : ∀ i : Fin n, σ (x i) = x (i - 1))
    (hx : LinearIndependent k x) (hg : adjoin k (Set.range x) = ⊤) :
    fixedField (Subgroup.zpowers σ) =
      adjoin k (Set.range (parameters (frequency (algebraMap k E a) x))) := by
  have hz := ha.map_of_injective (algebraMap k E).injective
  have hσ := parameterFixing ha hr
  apply le_antisymm
  · intro v hv
    have hfix := (mem_fixedField_iff _ _).mp hv σ (Subgroup.mem_zpowers σ)
    exact invariantProjection hz (σ.commutes a) (firstFrequency hz (σ.commutes a) hr)
      (firstPowerMem _) ((IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ) v
      (by rw [generateOverParameters ha x hx hg]; exact mem_top) hfix
  · rw [le_fixedField_iff_le_fixingSubgroup, Subgroup.zpowers_le]
    exact hσ

end NoetherCalogeroMoserAndBrauerObstructions.Cyclic
