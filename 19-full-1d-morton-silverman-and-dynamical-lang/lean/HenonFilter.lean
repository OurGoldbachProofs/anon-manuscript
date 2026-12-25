import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Henon

open Finset

variable {R : Type*} [CommRing R]

def tail (e : R) (n k : ℕ) : R :=
  ∑ j ∈ range (n+1), (n.choose j : R) *
    (if k ≤ j then e^j * (1-e)^(n-j) else 0)

theorem step (e : R) (n k : ℕ) :
    tail e (n+1) (k+1) = (1-e)*tail e n (k+1) + e*tail e n k := by
  let f (a b : ℕ) : R := if k+1 ≤ a then e^a * (1-e)^b else 0
  change (∑ j ∈ range (n+2), ((n+1).choose j : R) * f j (n+1-j)) = _
  rw [Finset.sum_choose_succ_mul]
  unfold tail
  rw [mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    have h : n+1-i = n-i+1 := by have := mem_range.mp hi; omega
    unfold f
    rw [h, pow_succ]
    split <;> ring
  · refine sum_congr rfl fun i _ => ?_
    unfold f
    simp only [Nat.succ_le_succ_iff, pow_succ e]
    split <;> ring

theorem adjacent (e : R) (n k : ℕ) (hk : k ≤ n) :
    tail e n k - tail e n (k+1) = n.choose k * e^k * (1-e)^(n-k) := by
  unfold tail
  rw [← sum_sub_distrib, sum_eq_single_of_mem k (mem_range.mpr (by omega))]
  · simp [mul_assoc]
  · intro i _ hne
    rcases lt_or_gt_of_ne hne with h | h
    · rw [ite_eq_right (by omega : ¬k ≤ i), ite_eq_right (by omega : ¬k+1 ≤ i)]
      ring
    · rw [ite_eq_left (by omega : k ≤ i), ite_eq_left (by omega : k+1 ≤ i)]
      ring

def indicator (e : R) (k : ℕ) := tail e (2*k-1) k

theorem binomialDifference (e : R) (k : ℕ) (hk : 1 ≤ k) :
    indicator e (k+1) - indicator e k =
      ((2*k-1).choose k : R) * e^k * (1-e)^k * (2*e-1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let n := 2*j+1
  have a := adjacent e n (j+1) (by unfold n; omega)
  have b := adjacent e n j (by unfold n; omega)
  rw [show n-(j+1) = j by unfold n; omega] at a
  rw [show n-j = j+1 by unfold n; omega,
      ← Nat.choose_symm_half j] at b
  rw [indicator, indicator, show 2*(j+1+1)-1 = n+1+1 by unfold n; omega,
      show 2*(j+1)-1 = n by unfold n; omega, step, step, step e n j,
      pow_succ e, pow_succ (1-e)]
  rw [pow_succ] at a b
  linear_combination -(1-e)^2 * a + e^2 * b

#print axioms step
#print axioms adjacent
#print axioms binomialDifference

end Henon
