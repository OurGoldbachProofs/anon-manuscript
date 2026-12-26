import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TensorRigidity.ParallelFibres

open Finset

def four (a : ℕ) := if a = 4 then 1 else 0
def few (a : ℕ) := if a ≤ 2 then 1 else 0

theorem count_lines {ι : Type} (s : Finset ι) (m : ι → ℕ)
    (h : ∀ i ∈ s, m i ≤ 4) :
    (∑ i ∈ s, m i) + (∑ i ∈ s, few (m i)) ≤
      s.card*3 + ∑ i ∈ s, four (m i) := by
  have c : s.card * 3 = ∑ _i ∈ s, (3 : ℕ) := by simp
  rw [c, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have := h i hi
  unfold four few
  split <;> split <;> omega

theorem too_many (N f b : ℕ) (h : N+b ≤ 256*3+f) (hn : 781 < N) :
    14+b ≤ f := by omega

theorem three_values (N f : ℕ) (h : N ≤ 27*2+f)
    (bounds : f ≤ 3+8 ∨ f ≤ 3+4+2*2 ∨ f ≤ 3+2*3) :
    N ≤ 65 := by omega

theorem two_axis_budget (N good : ℕ)
    (h : N ≤ 2*256 + 2*good)
    (hc : good ≤ 37+3*29 ∨ good ≤ 37+3*28 ∨ good ≤ 16*7) :
    N ≤ 760 := by omega

theorem three_dimensional_kernel (f b : ℕ)
    (h : 14+b ≤ f) (hb : 3*2*4 ≤ b) (hf : f ≤ 16+6+5*3) :
    False := by omega

theorem two_dimensional_kernel (f b : ℕ)
    (h : 14+b ≤ f) (hf : f ≤ 4+3*3*3)
    (hl : f ≤ 4+3*3 ∨ 64 ≤ b+24+3*4 ∨ 3*3*4 ≤ b) :
    False := by omega

theorem one_dimensional_kernel (f b : ℕ)
    (h : 14+b ≤ f) (hf : f ≤ 1+3*4) : False := by omega

theorem moving_support (f b : ℕ)
    (h : 14+b ≤ f) (hf : f ≤ 16)
    (hl : 16 ≤ b ∨ 64 ≤ b+24+12) : False := by omega

theorem incidence_bound (N m : ℕ) (h : N ≤ 341+5*3*m)
    (pack : 1+3*m+9*(m*(m-1)/2) ≤ 1024) :
    N ≤ 566 := by
  by_cases hm : 16 ≤ m
  · have hp := Nat.mul_le_mul hm (show 15 ≤ m-1 by omega)
    omega
  · omega

end TensorRigidity.ParallelFibres
