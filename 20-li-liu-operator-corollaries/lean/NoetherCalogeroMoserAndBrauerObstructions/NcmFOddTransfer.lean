import NoetherCalogeroMoserAndBrauerObstructions.NcmFOddSubstitution

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section

open IntermediateField Signed

variable (k : Type*) [Field k] (n : ℕ)

theorem scaled_elemVar (f g : ratField k n →ₐ[k] ratField k n) (s : ratField k n)
    (h : ∀ i, f (rootVar k n i) = s * g (rootVar k n i)) (i : Fin n) :
    f (elemVar k n i) = s ^ (i.val + 1) * g (elemVar k n i) := by
  have he : elemVar k n i =
      ∑ t ∈ Finset.univ.powersetCard (i.val + 1), ∏ j ∈ t, rootVar k n j := by
    simp only [elemVar, MvPolynomial.esymm, map_sum, map_prod, rootVar]
  rw [he, map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  simp only [map_prod, h, Finset.prod_mul_distrib, Finset.prod_const,
    (Finset.mem_powersetCard.mp ht).2]

/-- Compatibility of a field of invariants with changes of scale. -/
def scaleCompatible (T : IntermediateField k (ratField k n)) : Prop :=
  ∀ (f g : ratField k n →ₐ[k] ratField k n) (s : ratField k n),
    (∀ i, f (rootVar k n i) = s * g (rootVar k n i)) →
    ∀ K : IntermediateField k (ratField k n), s ∈ K → T.map g ≤ K → T.map f ≤ K

theorem scale_sym : scaleCompatible k n (symField k n) := by
  intro f g s h K hs hK
  apply map_le_iff_le_comap.mpr
  rw [symField_le_iff]
  intro i
  change f (elemVar k n i) ∈ K
  rw [scaled_elemVar k n f g s h i]
  exact K.mul_mem (pow_mem hs _) (hK ((map_mem_map _ g).mpr (elemVar_mem k n i)))

theorem scale_alt (hn : 2 ≤ n) (h₂ : (2 : k) ≠ 0) :
    scaleCompatible k n (altField k n) := by
  intro f g s h K hs hK
  have hsym := scale_sym k n f g s h K hs ((map_mono g (symField_le_altField k n)).trans hK)
  apply map_le_iff_le_comap.mpr
  rw [altField_eq_adjoin_vandermonde k n hn h₂, adjoin_le_iff]
  rintro _ (rfl | ⟨i,rfl⟩)
  · change f (orientedProduct k n) ∈ K
    have hd := hK ((map_mem_map _ g).mpr (orientedProduct_mem_alt k n))
    simp only [orientedProduct, map_prod, map_sub, h, ← mul_sub, Finset.prod_mul_distrib,
      Finset.prod_const]
    exact K.mul_mem (pow_mem hs _) (by simpa only [orientedProduct, map_prod, map_sub] using hd)
  · exact hsym ((map_mem_map _ f).mpr (elemVar_mem k n i))

end

end NoetherCalogeroMoserAndBrauerObstructions
