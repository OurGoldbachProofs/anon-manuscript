import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ModularTorus.BoxConvolution

open Finset

variable {X Y : Type}

/-- Sum a cumulative majorant by layers, including the empty layer below zero. -/
theorem count_pairs (s : Finset X) (t : Finset Y) (f : X → ℕ) (g : Y → ℕ)
    (r : ℕ) (b : ℕ → ℕ)
    (hb : ∀ i ≤ r, #{y ∈ t | g y ≤ i} ≤ ∑ j ∈ range (i+1), b j) :
    (∑ x ∈ s, #{y ∈ t | f x + g y ≤ r}) ≤
    ∑ j ∈ range (r+1), #{x ∈ s | f x + j ≤ r} * b j := by
  have step (x : X) :
      #{y ∈ t | f x + g y ≤ r} ≤
        ∑ j ∈ range (r+1), if f x + j ≤ r then b j else 0 := by
    rw [← sum_filter]
    by_cases hx : f x ≤ r
    · have h₁ : {y ∈ t | f x + g y ≤ r} = {y ∈ t | g y ≤ r - f x} := by
        ext y
        simp only [mem_filter, and_congr_right_iff]
        intro _
        omega
      have h₂ : {j ∈ range (r+1) | f x + j ≤ r} = range (r - f x + 1) := by
        ext j
        simp only [mem_filter, mem_range]
        omega
      rw [h₁, h₂]
      exact hb _ (Nat.sub_le _ _)
    · have h₀ : {y ∈ t | f x + g y ≤ r} = ∅ := by
        ext y
        simp only [mem_filter, notMem_empty, iff_false]
        omega
      rw [h₀, card_empty]
      exact Nat.zero_le _
  apply le_trans (sum_le_sum fun x _ => step x)
  rw [sum_comm]
  apply le_of_eq
  apply sum_congr rfl
  intro j _
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  rfl

theorem layer_bound (s : Finset X) (t : Finset Y) (f : X → ℕ) (g : Y → ℕ)
    (r : ℕ) (a b : ℕ → ℕ)
    (ha : ∀ i ≤ r, #{x ∈ s | f x ≤ i} ≤ a i)
    (hb : ∀ i ≤ r, #{y ∈ t | g y ≤ i} ≤ ∑ j ∈ range (i+1), b j) :
    (∑ x ∈ s, #{y ∈ t | f x + g y ≤ r}) ≤
    ∑ j ∈ range (r+1), a (r-j) * b j := by
  refine (count_pairs s t f g r b hb).trans (sum_le_sum ?_)
  intro j hj
  have hj' := mem_range.mp hj
  have he : {x ∈ s | f x + j ≤ r} = {x ∈ s | f x ≤ r-j} := by
    ext x
    simp only [mem_filter, and_congr_right_iff]
    intro _
    omega
  rw [he]
  exact Nat.mul_le_mul_right _ (ha _ (Nat.sub_le _ _))

end ModularTorus.BoxConvolution
