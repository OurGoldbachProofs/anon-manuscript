import NoetherCalogeroMoserAndBrauerObstructions.NcmFMonomialFields

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Monomial

noncomputable section

open IntermediateField Equiv.Perm

variable (k : Type*) [Field k] (m n : ℕ) [NeZero m]

theorem even_iff_fixes_alt (π : Equiv.Perm (Fin n)) :
    (∀ x ∈ altField k n, permAction k n π x = x) ↔ sign π = 1 := by
  constructor
  · intro h
    rcases Int.units_eq_one_or (sign π) with hπ | hπ
    · exact hπ
    by_cases h₂ : (2 : k) = 0
    · let : CharP k 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using h₂)
      exact (berlekampRoot_odd_ne k n π hπ (h _ (berlekampRoot_mem_alt k n))).elim
    · exact (orientedProduct_odd_ne k n h₂ π hπ (h _ (orientedProduct_mem_alt k n))).elim
  · exact fun h x hx => (mem_altField k n _).mp hx π h

theorem wreath_formula {ζ : k} (hz : IsPrimitiveRoot ζ m) :
    wreathAltField k m n = (altField k n).map (powerMap k m n) := by
  apply fixed_monomial k m n hz _ _ (map_mono _ (symField_le_altField k n))
  intro σ π c ha
  rw [IntermediateField.mem_fixingSubgroup_iff, ← even_iff_fixes_alt k n π]
  constructor
  · intro h x hx
    apply (powerMap k m n).injective
    change powerMap k m n (permAction k n π x) = powerMap k m n x
    rw [← powerEquivariance k m n ha]
    exact h _ ((map_mem_map _ _).mpr hx)
  · rintro h _ ⟨x,hx,rfl⟩
    change σ (powerMap k m n x) = powerMap k m n x
    rw [powerEquivariance k m n ha, h x hx]

def wreathEquiv {ζ : k} (hz : IsPrimitiveRoot ζ m) :
    wreathAltField k m n ≃ₐ[k] ratField k n :=
  (equivOfEq (wreath_formula k m n hz)).trans
    (((altField k n).equivMap (powerMap k m n)).symm.trans (alternatingEquiv k n))

end

end NoetherCalogeroMoserAndBrauerObstructions.Monomial
