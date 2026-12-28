import NoetherCalogeroMoserAndBrauerObstructions.NcmFDeterminantOne

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Monomial

noncomputable section

open IntermediateField Equiv.Perm

variable (k : Type*) [Field k] (m n : ℕ) [NeZero m]

theorem product_root_equation :
    Signed.productRoot k n ^ m = powerMap k m n (∏ i, rootVar k n i) := by
  rw [Signed.productRoot, ← Finset.prod_pow, map_prod]
  exact Finset.prod_congr rfl fun i _ => (powerMap_root k m n i).symm

theorem mixed_equation :
    mixedRoot k m n ^ m =
      powerMap k m n ((∏ i, rootVar k n i) * orientedProduct k n ^ m) := by
  rw [mixedRoot, mul_pow, product_root_equation, map_mul, map_pow]

omit [NeZero m] in
theorem productFix {σ : ratField k n ≃ₐ[k] ratField k n} {π : Equiv.Perm (Fin n)}
    {c : Fin n → k} (h : acts k m n σ π c) :
    σ (Signed.productRoot k n) = Signed.productRoot k n ↔ (∏ i, c i) = 1 := by
  rw [monomial_product k m n h]
  constructor
  · intro e
    apply (algebraMap k (ratField k n)).injective
    apply mul_right_cancel₀ (Signed.productRoot_ne k n)
    rw [map_one, one_mul, e]
  · intro e
    rw [e, map_one, one_mul]

theorem altFix {σ : ratField k n ≃ₐ[k] ratField k n} {π : Equiv.Perm (Fin n)}
    {c : Fin n → k} (ha : acts k m n σ π c) :
    σ ∈ ((altField k n).map (powerMap k m n)).fixingSubgroup ↔ sign π = 1 := by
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

theorem detOne_odd {ζ : k} (hz : IsPrimitiveRoot ζ m) (p : ℕ) (ho : Odd (m/p))
    (h₂ : (2 : k) ≠ 0) :
    detOneField k m n p = (altField k n).map (powerMap k m n) ⊔
      adjoin k {Signed.productRoot k n} := by
  apply fixed_monomial k m n hz _ _
    (le_sup_of_le_left (map_mono _ (symField_le_altField k n)))
  intro σ π c h
  rw [fixingSubgroup_sup, Subgroup.mem_inf, altFix k m n h, Signed.fixingGenerated]
  simp only [Set.mem_singleton_iff, forall_eq, productFix k m n h]
  constructor
  · rintro ⟨hπ,hc⟩
    rw [hπ, hc, map_one, one_pow, one_mul]
    exact ⟨rfl,rfl⟩
  · rintro ⟨hc,hd⟩
    have he := sign_factor k _ _ hd
    rw [he] at hc ⊢
    rcases Int.units_eq_one_or (sign π) with hπ | hπ
    · rw [hπ, map_one]
      exact ⟨rfl,rfl⟩
    · rw [hπ, coeffSign_negative, ho.neg_one_pow] at hc
      exact (h₂ (by rw [← one_add_one_eq_two, ← neg_eq_iff_add_eq_zero]; exact hc)).elim

theorem detOne_binary [CharP k 2] (p : ℕ) :
    detOneField k m n p = reflectionField k m n m := by
  unfold detOneField reflectionField
  congr 1
  funext π c
  rw [Nat.div_self (NeZero.pos m), pow_one]
  have h : coeffSign k (sign π) = 1 := by
    rcases Int.units_eq_one_or (sign π) with hπ | hπ
    · rw [hπ, map_one]
    · rw [hπ, coeffSign_negative, CharTwo.neg_one_eq_one]
  rw [h, mul_one]
  exact propext ⟨And.right, fun he => ⟨by rw [he, one_pow],he⟩⟩

end

end NoetherCalogeroMoserAndBrauerObstructions.Monomial
