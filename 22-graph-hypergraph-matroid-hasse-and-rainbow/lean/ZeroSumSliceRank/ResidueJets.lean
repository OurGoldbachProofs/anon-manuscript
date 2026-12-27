module
public import Mathlib

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

open Finset
namespace ZeroSumSliceRank

open Polynomial
variable {p : ℕ} [Fact p.Prime]

theorem jet_step (r x k : ℕ) (hk : k < p^r) :
    ((x + p^r).choose k : ZMod p) = x.choose k := by
  rw [← coeff_one_add_X_pow, ← coeff_one_add_X_pow, pow_add, add_pow_expChar_pow _ _ p,
    one_pow, mul_add, mul_one, coeff_add, coeff_mul_X_pow', ite_eq_right (not_le.mpr hk), add_zero]

theorem jet_reduce (r x k : ℕ) (hk : k < p^r) :
    (x.choose k : ZMod p) = (x % p^r).choose k := by
  have e (m : ℕ) : ((x % p^r + p^r*m).choose k : ZMod p) = (x % p^r).choose k := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, ← add_assoc, jet_step _ _ _ hk, ih]
  simpa only [Nat.mod_add_div] using e (x / p^r)

theorem jet_at (r x : ℕ) (b : ZMod (p^r)) :
    (((x + ((↑(p^r - 1 : ℕ) : ZMod (p^r)) - b).val).choose (p^r-1) : ZMod p) ≠ 0 ↔
      (x : ZMod (p^r)) = b) := by
  have hp : 0 < p^r := pow_pos (Fact.out : p.Prime).pos _
  let : NeZero (p^r) := ⟨hp.ne'⟩
  let z := (↑(p^r - 1 : ℕ) : ZMod (p^r)) - b
  have h : (x + z.val) % p^r = p^r - 1 ↔ (x : ZMod (p^r)) = b := by
    rw [← Nat.mod_eq_of_lt (show p^r-1 < p^r by omega), ← ZMod.natCast_eq_natCast_iff',
      Nat.cast_add, ZMod.natCast_zmod_val]
    dsimp [z]
    abel_nf
    constructor <;> intro e <;> linear_combination e
  rw [jet_reduce r _ _ (by omega)]
  change ((↑(Nat.choose ((x + z.val) % p^r) (p^r-1)) : ZMod p) ≠ 0 ↔ _)
  rw [← h]
  have := Nat.mod_lt (x+z.val) hp
  by_cases he : (x+z.val) % p^r = p^r-1
  · simp [he]
  simp [Nat.choose_eq_zero_of_lt (show (x + z.val) % p^r < p^r-1 by omega), he]

theorem jet_order_sharp (q : ℕ) (K : Type*) [Field K] (c : ℕ → K)
    (h : ∀ x < q, ∑ j ∈ range q, c j * x.choose j = 0) :
    ∀ i < q, c i = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    have e := h i hi
    rw [sum_eq_single_of_mem i (mem_range.mpr hi), Nat.choose_self, Nat.cast_one, mul_one] at e
    · exact e
    intro j _ hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rw [ih j hlt (hlt.trans hi), zero_mul]
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]

theorem shifted_coefficient (K : Type*) [Field K] (x j : ℕ) :
    ((taylor (1 : K)) (X ^ x)).coeff j = (x.choose j : K) := by
  rw [taylor_X_pow, C_1, coeff_X_add_one_pow]

end ZeroSumSliceRank
