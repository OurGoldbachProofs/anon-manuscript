import TwistCompatibility.Elliptic.SharpCounts.EqCubic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace TwistCompatibility.Elliptic.SharpCounts
open Matrix Module Finset
open scoped Classical
open TwistCompatibility.Upstream.Frequency
open Boundary.EqNine
variable {K : Type} [Field K] {n : ℕ}

variable [CharP K 2] [Fintype K] (G : Matrix (Fin n) (Fin n) K)
local notation "q" => Fintype.card K

omit [CharP K 2] in
theorem by_rank (j : ℕ) (hc : (univ.filter fun t => (phase G t).rank = j).card ≤
    n.choose j * q^j) (hj : j ≤ n) :
    (∑ t, if (phase G t).rank = j then q^(n-(phase G t).rank) else 0) ≤ n.choose j * q^n := by
  rw [← sum_filter]
  have h := sum_congr (s₁ := univ.filter fun t => (phase G t).rank = j) rfl
    (fun t ht => congrArg (fun d => q^(n-d)) (mem_filter.mp ht).2)
  rw [h,sum_const,smul_eq_mul]
  refine (Nat.mul_le_mul_right _ hc).trans ?_
  rw [mul_assoc,← pow_add,Nat.add_sub_of_le hj]

theorem rank_count (hn : n ≤ 3) (j : ℕ) (hj : j ≤ n) :
    (univ.filter fun t => (phase G t).rank = j).card ≤ n.choose j * q^j := by
  by_cases h : j = n
  · subst j
    simpa [Col] using (univ.filter fun t => (phase G t).rank = n).card_le_univ
  by_cases h0 : j = 0
  · subst j
    simp only [Nat.choose_zero_right,pow_zero,one_mul]
    apply card_le_one.mpr
    intro x hx y hy
    exact (zero_of_rank_zero G (mem_filter.mp hx).2).trans
      (zero_of_rank_zero G (mem_filter.mp hy).2).symm
  by_cases h1 : j = 1
  · subst j
    rw [Nat.choose_one_right,pow_one]
    exact rank_one_count G
  obtain rfl : n = 3 := by omega
  obtain rfl : j = 2 := by omega
  refine le_trans (card_le_card ?_) (singular G)
  exact fun t ht => mem_filter.mpr ⟨mem_univ _,le_of_eq (mem_filter.mp ht).2⟩

theorem weight (hn : n ≤ 3) :
    (∑ t, q^(n-(phase G t).rank)) ≤ 2^n * q^n := by
  have h (t : Col K n) : (phase G t).rank < n+1 := by
    simpa using Nat.lt_succ_of_le (phase G t).rank_le_card_width
  have he (t : Col K n) : q^(n-(phase G t).rank) =
      ∑ j ∈ range (n+1), if (phase G t).rank = j then q^(n-(phase G t).rank) else 0 := by
    simp [h t]
  conv_lhs => arg 2; ext t; rw [he t]
  rw [sum_comm]
  have hb (j : ℕ) (hj : j ∈ range (n+1)) :=
    by_rank G j (rank_count G hn j (Nat.le_of_lt_succ (mem_range.mp hj)))
      (Nat.le_of_lt_succ (mem_range.mp hj))
  exact (sum_le_sum hb).trans_eq (by rw [← sum_mul,Nat.sum_range_choose])

theorem budget (hn : n ≤ 3) :
    (∑ t, bil (phase G t) 0 0) ≤ (2:ℤ)^n * q^n * q^n := by
  have h (t : Col K n) : bil (phase G t) 0 0 = (q:ℤ)^(n - (phase G t).rank) * q^n := by
    have hb := (phase G t).rank_le_card_width
    rw [Fintype.card_fin] at hb
    rw [bil_zero,Fintype.card_fin,← pow_add,show 2*n - (phase G t).rank =
      n - (phase G t).rank + n by omega]
  simp_rw [h]
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast weight G hn) (by positivity)

end TwistCompatibility.Elliptic.SharpCounts
