import NoetherCalogeroMoserAndBrauerObstructions.NcmFArtinSchreier
import NoetherCalogeroMoserAndBrauerObstructions.NcmFVandermonde

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section

open Equiv.Perm

variable (k : Type*) [Field k] (n : ℕ)

def berlekampRoot : ratField k n :=
  ∑ a ∈ finPairsLT n, rootVar k n a.2 / (rootVar k n a.2 - rootVar k n a.1)

def berlekampDisc : ratField k n :=
  ∑ a ∈ finPairsLT n, rootVar k n a.2 * rootVar k n a.1 /
    (rootVar k n a.2 - rootVar k n a.1) ^ 2

variable [CharP k 2]

theorem ratField_char_two : CharP (ratField k n) 2 :=
  CharP.of_ringHom_of_ne_zero (algebraMap k (ratField k n)) 2 (by decide)

theorem berlekamp_equation :
    berlekampRoot k n ^ 2 + berlekampRoot k n = berlekampDisc k n := by
  let := ratField_char_two k n
  exact artinSchreier_pairs _ (rootVar_injective k n)

theorem permAction_berlekampRoot (σ : Equiv.Perm (Fin n)) :
    permAction k n σ (berlekampRoot k n) =
      berlekampRoot k n + parityBit (ratField k n) (sign σ) := by
  let := ratField_char_two k n
  simp only [berlekampRoot, map_sum, map_div₀, map_sub, permAction_rootVar]
  exact sum_oriented_relabel σ (fun i j => rootVar k n i / (rootVar k n i - rootVar k n j))
    fun _ _ hij => artinSchreier_flip _ _ ((rootVar_injective k n).ne hij)

theorem berlekampRoot_mem_alt : berlekampRoot k n ∈ altField k n := by
  apply (mem_altField k n _).mpr
  intro σ hσ
  rw [permAction_berlekampRoot, hσ, parityBit_one, add_zero]

theorem berlekampDisc_mem_sym : berlekampDisc k n ∈ symField k n := by
  let := ratField_char_two k n
  apply (mem_symField k n _).mpr
  intro σ
  rw [← berlekamp_equation, map_add, map_pow, permAction_berlekampRoot]
  rcases Int.units_eq_one_or (sign σ) with hs | hs
  · rw [hs, parityBit_one, add_zero]
  · rw [hs, parityBit_negative, CharTwo.add_sq, one_pow, add_add_add_comm,
      CharTwo.add_self_eq_zero, add_zero]

theorem berlekampRoot_odd_ne (τ : Equiv.Perm (Fin n)) (hτ : sign τ = -1) :
    permAction k n τ (berlekampRoot k n) ≠ berlekampRoot k n := by
  rw [permAction_berlekampRoot, hτ, parityBit_negative]
  exact ne_of_apply_ne (fun z => z - berlekampRoot k n) (by simp)

theorem altField_eq_adjoin_berlekamp (hn : 2 ≤ n) :
    altField k n = IntermediateField.adjoin k
      (insert (berlekampRoot k n) (Set.range (elemVar k n))) := by
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨τ, hτ⟩ := sign_surjective (Fin n) (-1)
  exact altField_eq_adjoin_generator k n _ (berlekampRoot_mem_alt k n) τ hτ
    (berlekampRoot_odd_ne k n τ hτ)

/-- In characteristic two the Vandermonde itself is symmetric. -/
theorem orientedProduct_mem_sym_char_two : orientedProduct k n ∈ symField k n := by
  let := ratField_char_two k n
  apply (mem_symField k n _).mpr
  intro σ
  rw [permAction_orientedProduct]
  rcases Int.units_eq_one_or (sign σ) with hs | hs
  · rw [hs, map_one, one_mul]
  · rw [hs, coeffSign_negative, CharTwo.neg_one_eq_one, one_mul]

end

end NoetherCalogeroMoserAndBrauerObstructions
