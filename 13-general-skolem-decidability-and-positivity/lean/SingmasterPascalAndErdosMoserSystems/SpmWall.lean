module

public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm

/-- The abstract incidence assumptions keep row uniqueness, decreasing
row order and the absence of duplicate displacement vectors. -/
def modelRows (s k : ℕ) : ℕ := 2^(s+1) - 2^k

theorem model_order {k l s : ℕ} (h : k < l) (b : l ≤ s) :
    modelRows s l < modelRows s k := by
  have a := Nat.pow_lt_pow_right (by decide : 1 < 2) h
  have c := Nat.pow_le_pow_right (by decide : 0 < 2) (show l ≤ s+1 by omega)
  unfold modelRows
  omega

theorem model_gap {k l i j s : ℕ} (hk : k < l) (hl : l ≤ s) (hi : i < j) (hj : j ≤ s)
    (a : l-k = j-i) (b : modelRows s k - modelRows s l = modelRows s i - modelRows s j) :
    k = i := by
  have c := Nat.pow_le_pow_right (by decide : 0 < 2) (show l ≤ s+1 by omega)
  have d := Nat.pow_le_pow_right (by decide : 0 < 2) (show j ≤ s+1 by omega)
  have e := Nat.pow_lt_pow_right (by decide : 1 < 2) hk
  have f := Nat.pow_lt_pow_right (by decide : 1 < 2) hi
  unfold modelRows at b
  have u : 2^l + 2^i = 2^j + 2^k := by omega
  have w : 1 < 2^(l-k) := one_lt_pow₀ (by decide) (by omega)
  rw [show 2^l = 2^k*2^(l-k) by rw [← pow_add, Nat.add_sub_of_le hk.le],
      show 2^j = 2^i*2^(l-k) by rw [a, ← pow_add, Nat.add_sub_of_le hi.le]] at u
  rcases lt_trichotomy k i with lt|eq|gt
  · nlinarith [Nat.pow_lt_pow_right (by decide : 1 < 2) lt]
  · exact eq
  · nlinarith [Nat.pow_lt_pow_right (by decide : 1 < 2) gt]

/-- A moving block has unbounded cardinality even though each column
and each fixed pair is present at only finitely many heights. -/
def modelBlock (s : ℕ) := Finset.Icc (s+2) (2*s+2)

theorem single_cut (k : ℕ) : ∀ s ≥ k, k ∉ modelBlock s := by
  intro s hs
  simp only [modelBlock, Finset.mem_Icc]
  omega

theorem finite_pair (k l : ℕ) :
    {s : ℕ | k ∈ modelBlock s ∧ l ∈ modelBlock s}.Finite :=
  (Set.finite_Iio k).subset fun s hs => lt_of_not_ge fun h => single_cut k s h hs.1

theorem no_uniform_block : ¬ ∃ B : ℕ, ∀ s, (modelBlock s).card ≤ B := by
  rintro ⟨B,h⟩
  specialize h B
  rw [modelBlock, Nat.card_Icc] at h
  omega

end Spm
