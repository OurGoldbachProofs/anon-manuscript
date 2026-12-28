import NoetherCalogeroMoserAndBrauerObstructions.NcmSymmetricBasis
import NoetherCalogeroMoserAndBrauerObstructions.NcmFOrientationGenerator

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section

open Matrix Equiv.Perm

variable (k : Type*) [Field k] (n : ℕ)

theorem last_even_coefficient (he : Even n) (i : Fin n) (hi : i.val = n - 1) :
    spectralTuple k n i = (lax (rootVar k n)).det * ∏ j, rootVar k n j := by
  have h0 : i.val % 2 ≠ 0 := by obtain ⟨m, hm⟩ := he; omega
  rw [spectralTuple, ite_eq_right h0, show n - (i.val + 1) = 0 by omega,
    ← spectral_product, det_eq_sign_charpoly_coeff, Fintype.card_fin, he.neg_one_pow, one_mul]

theorem ratio_of_orientations_mem (p : ratField k n)
    (hp : ∀ σ, permAction k n σ p = coeffSign (ratField k n) (sign σ) * p) :
    p / orientedProduct k n ∈ symField k n := by
  apply (mem_symField k n _).mpr
  intro σ
  rw [map_div₀, hp, permAction_orientedProduct]
  rcases Int.units_eq_one_or (sign σ) with h | h
  · rw [h, map_one, one_mul, one_mul]
  · rw [h, coeffSign_negative, neg_one_mul, neg_one_mul, neg_div_neg_eq]

theorem last_even_orientation (hn : 2 ≤ n) (he : Even n) (h₂ : (2 : k) ≠ 0) :
    ∃ p : ratField k n, p ∈ altField k n ∧ p ≠ 0 ∧
      (∀ σ, permAction k n σ p = coeffSign (ratField k n) (sign σ) * p) ∧
      ∀ i : Fin n, i.val = n - 1 → spectralTuple k n i = p ^ 2 * ∏ j, rootVar k n j := by
  obtain ⟨p, hp, hs⟩ := lax_orientation_root k n h₂
  refine ⟨p, signGenerator_mem k n p hs, ?_, hs, ?_⟩
  · intro h
    let i : Fin n := ⟨n-1, by omega⟩
    apply ((spectral_independence k n hn).transcendental i).ne_zero
    rw [last_even_coefficient k n he i rfl, ← hp, h, zero_pow (by decide : 2 ≠ 0), zero_mul]
  · intro i hi
    rw [last_even_coefficient k n he i hi, hp]

/-- For even rank the last coordinate represents the product discriminant
square class in the symmetric field. -/
theorem last_even_square_class (hn : 2 ≤ n) (he : Even n) (h₂ : (2 : k) ≠ 0) :
    ∃ q : ratField k n, q ∈ symField k n ∧ q ≠ 0 ∧
      ∀ i : Fin n, i.val = n - 1 → spectralTuple k n i =
        q ^ 2 * (orientedProduct k n ^ 2 * ∏ j, rootVar k n j) := by
  obtain ⟨p, _, hp, hs, hf⟩ := last_even_orientation k n hn he h₂
  refine ⟨p / orientedProduct k n, ratio_of_orientations_mem k n p hs,
    div_ne_zero hp (orientedProduct_nonzero k n), ?_⟩
  intro i hi
  rw [hf i hi, div_pow, ← mul_assoc,
    div_mul_cancel₀ _ (pow_ne_zero _ (orientedProduct_nonzero k n))]

end

end NoetherCalogeroMoserAndBrauerObstructions
