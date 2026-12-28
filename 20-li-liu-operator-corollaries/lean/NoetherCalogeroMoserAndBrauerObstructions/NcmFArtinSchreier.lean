import NoetherCalogeroMoserAndBrauerObstructions.NcmFPairs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section

open Equiv.Perm

variable {K : Type*} [Field K] [CharP K 2]

theorem artinSchreier_flip (x y : K) (h : x ≠ y) :
    x / (x - y) = y / (y - x) + 1 := by
  rw [← neg_sub x y, CharTwo.neg_eq]
  rw [← sub_eq_iff_eq_add', ← sub_div, div_self (sub_ne_zero.mpr h)]

theorem artinSchreier_pair (x y : K) (h : x ≠ y) :
    (x / (x - y)) ^ 2 + x / (x - y) = x * y / (x - y) ^ 2 := by
  rw [← CharTwo.sub_eq_add, div_pow]
  have hn := sub_ne_zero.mpr h
  field_simp
  ring

/-- The pair formula also applies to any injective tuple in a field of
characteristic two. It does not require algebraic independence. -/
theorem artinSchreier_pairs {n : ℕ} (x : Fin n → K) (hx : Function.Injective x) :
    (∑ a ∈ finPairsLT n, x a.2 / (x a.2 - x a.1)) ^ 2 +
      (∑ a ∈ finPairsLT n, x a.2 / (x a.2 - x a.1)) =
    ∑ a ∈ finPairsLT n, x a.2 * x a.1 / (x a.2 - x a.1) ^ 2 := by
  rw [CharTwo.sum_sq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a ha =>
    artinSchreier_pair _ _ (hx.ne (mem_finPairsLT.mp ha).ne)

end

end NoetherCalogeroMoserAndBrauerObstructions
