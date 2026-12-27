module

public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section

namespace SymmetricTableauxAndCodingBounds.Symmetric

open Finset MvPolynomial
variable {σ R : Type*} [Fintype σ] [CommRing R]

def elementary (x : σ → R) (k : ℕ) := ∑ s ∈ powersetCard k (univ : Finset σ), ∏ i ∈ s, x i

section Mark
variable [DecidableEq σ] (x : σ → R) (i : σ)

def marked (k : ℕ) := ∑ s ∈ powersetCard k (univ : Finset σ) with i ∈ s, ∏ a ∈ s, x a

lemma mark_step (k : ℕ) :
    marked x i (k+1) = x i * (elementary x k - marked x i k) := by
  have split := sum_filter_add_sum_filter_not (powersetCard k (univ : Finset σ))
    (fun s => i ∈ s) (fun s => ∏ a ∈ s, x a)
  unfold elementary marked
  rw [← split, add_sub_cancel_left, mul_sum]
  refine sum_bij' (fun s _ => s.erase i) (fun s _ => insert i s) ?_ ?_ ?_ ?_ ?_
  · intro s h
    obtain ⟨hs,hi⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨mem_powersetCard_univ.mpr ?_,notMem_erase _ _⟩
    exact Nat.succ.inj ((card_erase_add_one hi).trans (mem_powersetCard_univ.mp hs))
  · intro s h
    obtain ⟨hs,hi⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_powersetCard_univ.mpr
      ((card_insert_of_notMem hi).trans (congrArg Nat.succ (mem_powersetCard_univ.mp hs))),
      mem_insert_self _ _⟩
  · exact fun _ h => insert_erase (mem_filter.mp h).2
  · exact fun _ h => erase_insert (mem_filter.mp h).2
  · exact fun _ h => (mul_prod_erase _ _ (mem_filter.mp h).2).symm

lemma mark_sum (k : ℕ) :
    (∑ i, marked x i k) = k * elementary x k := by
  simp only [marked, sum_filter]
  rw [sum_comm, elementary, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mem_powersetCard_univ.mp hs]

lemma mark_unroll (k : ℕ) : marked x i k =
    ∑ t ∈ range k, (-1) ^ t * elementary x (k - (t+1)) * x i ^ (t+1) := by
  induction k with
  | zero => simp [marked, sum_filter]
  | succ k ih =>
    rw [mark_step, ih, sum_range_succ', mul_sub, mul_sum, sub_eq_neg_add, ← sum_neg_distrib]
    congr 1
    · refine sum_congr rfl fun t _ => ?_
      rw [Nat.succ_sub_succ_eq_sub, pow_succ (-1 : R), pow_succ (x i) (t+1)]
      ring
    · simp [mul_comm]

end Mark

/-- Mark a letter, remove it, and iterate the resulting two-term recursion. -/
theorem newton_values (x : σ → R) (k : ℕ) :
    k * elementary x k =
    ∑ j ∈ Icc 1 k, (-1) ^ (j-1) * elementary x (k-j) * ∑ i, x i ^ j := by
  classical
  rw [← mark_sum]
  simp only [mark_unroll, mul_sum]
  rw [sum_comm]
  refine sum_bij' (fun t _ => t+1) (fun j _ => j-1) ?_ ?_ ?_ ?_ ?_
  · simp only [mem_range, mem_Icc]; omega
  · simp only [mem_range, mem_Icc]; omega
  · exact fun _ _ => Nat.add_sub_cancel _ _
  · exact fun _ h => Nat.sub_add_cancel (mem_Icc.mp h).1
  · simp

theorem newton (σ : Type*) [Fintype σ] (R : Type*) [CommRing R] (k : ℕ) :
    k * esymm σ R k =
    ∑ j ∈ Icc 1 k, (-1) ^ (j-1) * esymm σ R (k-j) * psum σ R j :=
  newton_values (X (σ := σ) (R := R)) k

theorem newton_above_degree (x : σ → R) {k : ℕ} (h : Fintype.card σ < k) :
    (∑ j ∈ Icc 1 k, (-1) ^ (j-1) * elementary x (k-j) * ∑ i, x i ^ j) = 0 := by
  rw [← newton_values, elementary]
  have hs : powersetCard k (univ : Finset σ) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro s hs
    exact h.not_ge ((mem_powersetCard_univ.mp hs) ▸ card_le_univ s)
  rw [hs, sum_empty, mul_zero]

end SymmetricTableauxAndCodingBounds.Symmetric
