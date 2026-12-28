import NoetherCalogeroMoserAndBrauerObstructions.NcmFEvenD

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section

open IntermediateField Signed

variable (k : Type*) [Field k]

theorem signed_rank_two_alt : altField k 2 = ⊤ := by
  apply top_unique
  intro x _
  apply (mem_altField k 2 x).mpr
  intro σ hσ
  have h : ∀ τ : Equiv.Perm (Fin 2), Equiv.Perm.sign τ = 1 → τ = 1 := by decide
  rw [h σ hσ, map_one]
  rfl

theorem signed_rank_two_D_tuple (h₂ : (2 : k) ≠ 0) :
    ∃ z : Fin 2 → ratField k 2,
      base k 2 ⊔ adjoin k {productRoot k 2, delta k 2} = adjoin k (Set.range z) := by
  have ht : (altField k 2).map (substitute k 2) =
      adjoin k (Set.range (substitute k 2 ∘ rootVar k 2)) := by
    rw [signed_rank_two_alt, Set.range_comp, ← adjoin_map, show adjoin k (Set.range (rootVar k 2)) = ⊤ from Cyclic.coordinateGenerate k 2]
  rw [signed_double_delta k 2 (by decide) h₂]
  rw [ht]
  let z : Fin 2 → ratField k 2 := ![y k 2 0, productRoot k 2]
  let L := adjoin k (Set.range z)
  have h₀ : y k 2 0 ∈ L := subset_adjoin k _ ⟨0, rfl⟩
  have ht' : productRoot k 2 ∈ L := subset_adjoin k _ ⟨1, rfl⟩
  have h₁ : y k 2 1 ∈ L := by
    have h := L.div_mem (pow_mem ht' 2) h₀
    rw [productRoot, Fin.prod_univ_two, mul_pow, y,
      mul_div_cancel_left₀ _ (pow_ne_zero _ (rootVar_ne_zero k 2 0))] at h
    exact h
  refine ⟨z, le_antisymm (sup_le (adjoin_le_iff.mpr ?_) (adjoin_simple_le_iff.mpr ht')) ?_⟩
  · rintro _ ⟨i,rfl⟩
    rw [Function.comp_apply, substitute_root]
    fin_cases i
    · exact h₀
    · exact h₁
  · apply adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · have hl : y k 2 0 ∈ adjoin k (Set.range (substitute k 2 ∘ rootVar k 2)) :=
        subset_adjoin k _ ⟨0, substitute_root k 2 0⟩
      exact (show adjoin k (Set.range (substitute k 2 ∘ rootVar k 2)) ≤
        _ ⊔ adjoin k {productRoot k 2} from le_sup_left) hl
    · exact (show adjoin k {productRoot k 2} ≤
        adjoin k (Set.range (substitute k 2 ∘ rootVar k 2)) ⊔ _ from le_sup_right)
        (mem_adjoin_simple_self k _)

def signedRankTwoDEquiv (h₂ : (2 : k) ≠ 0) :
    ↥(base k 2 ⊔ adjoin k {productRoot k 2, delta k 2}) ≃ₐ[k] ratField k 2 :=
  signedEquiv k 2 _ le_sup_left _ (signed_rank_two_D_tuple k h₂).choose_spec

end

end NoetherCalogeroMoserAndBrauerObstructions
