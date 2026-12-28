import NoetherCalogeroMoserAndBrauerObstructions.NcmFAction
import Mathlib.Algebra.CharP.Two

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section

open Equiv.Perm

theorem permutation_sign_product {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    sign σ = ∏ a ∈ finPairsLT n, if σ a.1 ≤ σ a.2 then -1 else 1 := by
  change sign σ = signAux σ
  induction σ using swap_induction_on with
  | one => rw [map_one, signAux_one]
  | swap_mul _ _ _ h ih => rw [map_mul, signAux_mul, ih, sign_swap h, signAux_swap h]

variable (K : Type*) [Field K]

/-- Multiplicative sign in a given coefficient field. -/
def coeffSign : ℤˣ →* K := (Int.castRingHom K).toMonoidHom.comp (Units.coeHom ℤ)

theorem coeffSign_negative : coeffSign K (-1) = -1 := by
  change ((↑(-1 : ℤˣ) : ℤ) : K) = -1
  simp

/-- Additive parity character in characteristic two. -/
def parityBit (u : ℤˣ) : K := if u = 1 then 0 else 1

theorem parityBit_one : parityBit K 1 = 0 := by simp [parityBit]

theorem parityBit_negative : parityBit K (-1) = 1 := by
  simp [parityBit, show (-1 : ℤˣ) ≠ 1 by decide]

variable [CharP K 2]

theorem parityBit_mul (u v : ℤˣ) :
    parityBit K (u * v) = parityBit K u + parityBit K v := by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;>
    simp [parityBit_one, parityBit_negative, CharTwo.add_self_eq_zero]

theorem parityBit_prod {ι : Type*} (s : Finset ι) (f : ι → ℤˣ) :
    parityBit K (∏ i ∈ s, f i) = ∑ i ∈ s, parityBit K (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [parityBit_one]
  | insert a t ha ih => rw [Finset.prod_insert ha, parityBit_mul, ih, Finset.sum_insert ha]

end

end NoetherCalogeroMoserAndBrauerObstructions
