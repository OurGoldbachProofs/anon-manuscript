import NoetherCalogeroMoserAndBrauerObstructions.NcmCCharacters
import NoetherCalogeroMoserAndBrauerObstructions.NcmFTerminal
import NoetherCalogeroMoserAndBrauerObstructions.NcmFEvenCoefficient

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section

open IntermediateField Signed

variable (k : Type*) [Field k] (n : ℕ)

theorem substitute_product :
    substitute k n (∏ i, rootVar k n i) = productRoot k n ^ 2 := by
  rw [map_prod, productRoot, ← Finset.prod_pow]
  simp only [substitute_root, y]

theorem signed_spectral_basis (hn : 2 ≤ n) :
    base k n = adjoin k (Set.range (substitute k n ∘ spectralTuple k n)) := by
  rw [base, symmetric_basis k n hn, adjoin_map, Set.range_comp]

theorem signed_even_B_tuple (hn : 2 ≤ n) (he : Even n) (h₂ : (2 : k) ≠ 0) :
    ∃ z : Fin n → ratField k n,
      base k n ⊔ adjoin k {productRoot k n * delta k n} = adjoin k (Set.range z) := by
  obtain ⟨q, hq, hne, hs⟩ := last_even_square_class k n hn he h₂
  let s := substitute k n q
  have hm : s ∈ base k n := (map_mem_map _ _).mpr hq
  have hz : s ≠ 0 := (map_ne_zero_iff _ (substitute k n).injective).mpr hne
  refine ⟨_, terminal_square_root (by omega : 1 ≤ n) _ _ (signed_spectral_basis k n hn)
    (productRoot k n * delta k n) s hm hz ?_⟩
  intro i hi
  rw [Function.comp_apply, hs i hi, map_mul, map_mul, map_pow, map_pow, substitute_product,
    mul_pow, mul_pow, mul_comm (productRoot k n ^ 2)]
  rfl

/-- Rationality after adjoining the square root of the product discriminant,
for even rank. -/
def signedEvenBEquiv (hn : 2 ≤ n) (he : Even n) (h₂ : (2 : k) ≠ 0) :
    ↥(base k n ⊔ adjoin k {productRoot k n * delta k n}) ≃ₐ[k] ratField k n :=
  signedEquiv k n _ le_sup_left _ (signed_even_B_tuple k n hn he h₂).choose_spec

end

end NoetherCalogeroMoserAndBrauerObstructions
