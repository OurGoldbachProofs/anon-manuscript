import NoetherCalogeroMoserAndBrauerObstructions.NcmFInversions

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section

open Equiv.Perm Finset

variable {n : ℕ} {K : Type*} [Field K]

theorem product_skew_relabel (σ : Equiv.Perm (Fin n)) (g : Fin n → Fin n → K)
    (hg : ∀ i j, i ≠ j → g i j = -g j i) :
    ∏ a ∈ finPairsLT n, g (σ a.2) (σ a.1) =
      coeffSign K (sign σ) * ∏ a ∈ finPairsLT n, g a.2 a.1 := by
  let f := fun a : Σ _ : Fin n, Fin n => g a.2 a.1
  have hperm : ∏ a ∈ finPairsLT n, f (signBijAux σ a) = ∏ a ∈ finPairsLT n, g a.2 a.1 :=
    prod_nbij (signBijAux σ) signBijAux_mem signBijAux_injOn signBijAux_surj (fun _ _ => rfl)
  rw [← hperm, permutation_sign_product, map_prod, ← prod_mul_distrib]
  apply prod_congr rfl
  intro a ha
  by_cases h : σ a.2 < σ a.1
  · simp [f, signBijAux, h, h.not_ge]
  · simp [f, signBijAux, h, le_of_not_gt h, coeffSign_negative]
    exact hg _ _ (σ.injective.ne (mem_finPairsLT.mp ha).ne)

theorem sum_oriented_relabel [CharP K 2] (σ : Equiv.Perm (Fin n)) (g : Fin n → Fin n → K)
    (hg : ∀ i j, i ≠ j → g i j = g j i + 1) :
    ∑ a ∈ finPairsLT n, g (σ a.2) (σ a.1) =
      (∑ a ∈ finPairsLT n, g a.2 a.1) + parityBit K (sign σ) := by
  let f := fun a : Σ _ : Fin n, Fin n => g a.2 a.1
  have hperm : ∑ a ∈ finPairsLT n, f (signBijAux σ a) = ∑ a ∈ finPairsLT n, g a.2 a.1 :=
    sum_nbij (signBijAux σ) signBijAux_mem signBijAux_injOn signBijAux_surj (fun _ _ => rfl)
  rw [← hperm, permutation_sign_product, parityBit_prod, ← sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  by_cases h : σ a.2 < σ a.1
  · simp [f, signBijAux, h, h.not_ge, parityBit_one]
  · simp [f, signBijAux, h, le_of_not_gt h, parityBit_negative]
    exact hg _ _ (σ.injective.ne (mem_finPairsLT.mp ha).ne)

end

end NoetherCalogeroMoserAndBrauerObstructions
