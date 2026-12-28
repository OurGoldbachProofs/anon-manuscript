import NoetherCalogeroMoserAndBrauerObstructions.NcmAlternating
import NoetherCalogeroMoserAndBrauerObstructions.NcmFEvenB

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section

open IntermediateField Signed

variable (k : Type*) [Field k] (n : ℕ)

theorem signed_alternating_delta (hn : 2 ≤ n) (h₂ : (2 : k) ≠ 0) :
    (altField k n).map (substitute k n) = base k n ⊔ adjoin k {delta k n} := by
  rw [altField_eq_adjoin_vandermonde k n hn h₂, adjoin_map, Set.image_insert_eq,
    ← Set.singleton_union, adjoin_union, sup_comm, base, symField_eq_adjoin, adjoin_map]
  rfl

theorem signed_double_delta (hn : 2 ≤ n) (h₂ : (2 : k) ≠ 0) :
    base k n ⊔ adjoin k {productRoot k n, delta k n} =
      (altField k n).map (substitute k n) ⊔ adjoin k {productRoot k n} := by
  rw [signed_alternating_delta k n hn h₂, ← Set.singleton_union, adjoin_union,
    sup_comm (adjoin k {productRoot k n}), sup_assoc]

theorem signed_even_D_tuple (hn : 4 ≤ n) (he : Even n) (h₂ : (2 : k) ≠ 0) :
    ∃ z : Fin n → ratField k n,
      base k n ⊔ adjoin k {productRoot k n, delta k n} = adjoin k (Set.range z) := by
  have hn' : 2 ≤ n := by omega
  obtain ⟨p, hp, hne, _, hs⟩ := last_even_orientation k n hn' he h₂
  obtain ⟨a, _, ha⟩ := square_basis k n hn' h₂
  let s := substitute k n p
  have hm : s ∈ (altField k n).map (substitute k n) := (map_mem_map _ _).mpr hp
  have hz : s ≠ 0 := (map_ne_zero_iff _ (substitute k n).injective).mpr hne
  have ht : (altField k n).map (substitute k n) =
      adjoin k (Set.range (substitute k n ∘ orientedTuple k n a)) := by
    rw [ha, adjoin_map, Set.range_comp]
  rw [signed_double_delta k n hn' h₂]
  refine ⟨_, terminal_square_root (by omega : 1 ≤ n) _ _ ht (productRoot k n) s hm hz ?_⟩
  intro i hi
  rw [Function.comp_apply, orientedTuple, ite_eq_right (by omega), hs i hi,
    map_mul, map_pow, substitute_product, mul_pow]

/-- The orientation coordinate replaces the first coefficient. A second
square root replaces the last coefficient, a distinct slot from rank four. -/
def signedEvenDEquiv (hn : 4 ≤ n) (he : Even n) (h₂ : (2 : k) ≠ 0) :
    ↥(base k n ⊔ adjoin k {productRoot k n, delta k n}) ≃ₐ[k] ratField k n :=
  signedEquiv k n _ le_sup_left _ (signed_even_D_tuple k n hn he h₂).choose_spec

end

end NoetherCalogeroMoserAndBrauerObstructions
