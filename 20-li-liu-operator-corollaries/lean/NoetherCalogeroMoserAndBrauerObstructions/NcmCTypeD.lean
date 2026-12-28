import NoetherCalogeroMoserAndBrauerObstructions.NcmCWeylFields
import NoetherCalogeroMoserAndBrauerObstructions.NcmFRankTwo

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Signed

noncomputable section

open IntermediateField

variable (k : Type*) [Field k] (n : ℕ)

theorem elementalLast (i : Fin n) (hi : i.val = n-1) :
    elemVar k n i = ∏ j, rootVar k n j := by
  have he : i.val + 1 = (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  rw [elemVar, MvPolynomial.esymm, he, Finset.powersetCard_self, Finset.sum_singleton,
      map_prod]
  rfl

theorem typeD_generators (h₂ : (2 : k) ≠ 0) (hn : 1 ≤ n) :
    typeD k n = adjoin k (Set.range
      (replaceTerminal (substitute k n ∘ elemVar k n) (productRoot k n))) := by
  have ht := terminal_square_root hn _ _ (baseFormula k n) (productRoot k n)
    1 (base k n).one_mem one_ne_zero (by
      intro i hi
      rw [Function.comp_apply, elementalLast k n i hi, substitute_product, one_mul])
  rw [typeD_eq k n h₂, ht, one_mul]

def typeBEquiv (h₂ : (2 : k) ≠ 0) : typeB k n ≃ₐ[k] ratField k n :=
  (equivOfEq (typeB_eq k n h₂)).trans (baseEquiv k n)

def typeDEquiv (h₂ : (2 : k) ≠ 0) (hn : 1 ≤ n) : typeD k n ≃ₐ[k] ratField k n :=
  signedEquiv k n _ (by rw [typeD_eq k n h₂]; exact le_sup_left)
    _ (typeD_generators k n h₂ hn)

def evenPermutationsEquiv (h₂ : (2 : k) ≠ 0) (hn : 2 ≤ n) :
    evenPermutations k n ≃ₐ[k] ratField k n :=
  (equivOfEq ((evenPermutations_eq k n h₂).trans (signed_alternating_delta k n hn h₂).symm)).trans
    (((altField k n).equivMap (substitute k n)).symm.trans (alternatingEquiv k n))

def typeBPlusEvenEquiv (h₂ : (2 : k) ≠ 0) (hn : 2 ≤ n) (he : Even n) :
    typeBPlus k n ≃ₐ[k] ratField k n :=
  (equivOfEq (typeBPlus_eq k n h₂)).trans (signedEvenBEquiv k n hn he h₂)

def typeDPlusEvenEquiv (h₂ : (2 : k) ≠ 0) (hn : 2 ≤ n) (he : Even n) :
    typeDPlus k n ≃ₐ[k] ratField k n := by
  apply (equivOfEq (typeDPlus_eq k n h₂)).trans
  by_cases h : n = 2
  · subst n
    exact signedRankTwoDEquiv k h₂
  · have hn' : 4 ≤ n := by obtain ⟨m,hm⟩ := he; omega
    exact signedEvenDEquiv k n hn' he h₂

end

end NoetherCalogeroMoserAndBrauerObstructions.Signed
