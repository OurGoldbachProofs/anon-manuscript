module

public import GRHDeep.PrimeGaps

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeepExt
noncomputable section
open GRHPillars GRHDeep Finset Real

namespace Moments

def radius (X : ℝ) := 10^23 * √X * log (3*X)

lemma gap (hg : PrimitiveGRH) {X : ℝ} {i : ℕ} (hi : i ∈ primeIndices X) :
    (primeGap i:ℝ) ≤ radius X := by
  have hp : (1:ℝ) ≤ Nat.nth Nat.Prime i := by exact_mod_cast (nth_prime i).pos
  have hl := log_nonneg (show 1 ≤ 3 * (Nat.nth Nat.Prime i:ℝ) by linarith)
  have hx := mem_primeIndices.mp hi
  refine (prime_gap hg i).trans ?_
  unfold radius
  gcongr

lemma tail (hg : PrimitiveGRH) {X : ℝ} (hx : 2 ≤ X) {j : ℕ} (hj : 1 ≤ j) :
    ((longGaps X j).card:ℝ) * (j:ℝ)^2 ≤ radius X ^ 2 := by
  refine (prime_gap_tail hg X j hx (by exact_mod_cast hj)).trans_eq ?_
  rw [radius,mul_pow,mul_pow,sq_sqrt (by linarith),← pow_mul]

lemma step (j k : ℕ) :
    ((j:ℝ)+1)^k - (j:ℝ)^k ≤ (k:ℝ) * ((j:ℝ)+1)^(k-1) := by
  refine (le_abs_self _).trans ((abs_pow_sub_pow_le ((j:ℝ)+1) j k).trans_eq ?_)
  rw [add_sub_cancel_left, abs_one,one_mul, abs_of_nonneg (by positivity : 0 ≤ (j:ℝ)+1),
    abs_of_nonneg (Nat.cast_nonneg _),max_eq_left (by linarith)]

lemma powers (k : ℕ) (hk : 1 ≤ k) (d : ℕ) :
    (d:ℝ)^k ≤ ∑ j ∈ Icc 1 d, (k:ℝ) * (j:ℝ)^(k-1) := by
  induction d with
  | zero => simp [zero_pow (show k ≠ 0 by omega)]
  | succ d ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ d+1)]
    push_cast
    linarith only [ih,step d k]

lemma layers (hg : PrimitiveGRH) {X : ℝ} (k : ℕ) (hk : 1 ≤ k) :
    (∑ n ∈ primeIndices X, (primeGap n:ℝ)^k) ≤
    ∑ j ∈ Icc 1 ⌊radius X⌋₊, ((longGaps X j).card:ℝ) * (k * (j:ℝ)^(k-1)) := by
  trans ∑ n ∈ primeIndices X, ∑ j ∈ Icc 1 ⌊radius X⌋₊,
    if (j:ℝ) ≤ primeGap n then k * (j:ℝ)^(k-1) else 0
  · refine sum_le_sum fun n hn => (powers k hk _).trans_eq ?_
    rw [← sum_filter]
    have hu := Nat.le_floor (gap hg hn)
    refine sum_congr ?_ fun _ _ => rfl
    ext i
    simp only [mem_filter,mem_Icc,Nat.cast_le]
    omega
  rw [sum_comm]
  apply le_of_eq
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

end Moments

open Moments

/-- Interpolation, including k = 2. -/
theorem prime_gap_moments (hg : PrimitiveGRH) (X : ℝ) (hx : 2 ≤ X)
    (k : ℕ) (hk : 2 ≤ k) :
    (∑ n ∈ primeIndices X, (primeGap n:ℝ)^k) ≤
      2 * 10^46 * X * log (3*X)^3 * (10^23 * √X * log (3*X))^(k-2) := by
  have hl := one_le_log (by linarith : 4 ≤ 3*X)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (prime_gap_second_moment hg X hx)
    (by positivity : 0 ≤ (10^23 * √X * log (3*X))^(k-2)))
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  calc
    _ = (primeGap i:ℝ)^2 * (primeGap i:ℝ)^(k-2) := by rw [← pow_add,Nat.add_sub_of_le hk]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (gap hg hi) _)
      (sq_nonneg _)

/-- For k > 2 the tail sum avoids the logarithmic loss of interpolation. -/
theorem prime_gap_higher (hg : PrimitiveGRH) (X : ℝ) (hx : 2 ≤ X)
    (k : ℕ) (hk : 3 ≤ k) :
    (∑ n ∈ primeIndices X, (primeGap n:ℝ)^k) ≤
      k * (10^23 * √X * log (3*X))^k := by
  have hl := one_le_log (by linarith : 4 ≤ 3*X)
  have hr : 0 ≤ radius X := by unfold radius; positivity
  refine (layers hg k (by omega)).trans ?_
  calc
    _ ≤ ∑ _j ∈ Icc 1 ⌊radius X⌋₊, k * radius X ^ 2 * radius X ^ (k-3) := by
      refine sum_le_sum fun j hj => ?_
      have he : (j:ℝ) ≤ radius X := (Nat.le_floor_iff hr).mp (mem_Icc.mp hj).2
      calc
        _ = k * (((longGaps X j).card:ℝ) * (j:ℝ)^2) * (j:ℝ)^(k-3) := by
          rw [show k-1 = 2 + (k-3) by omega, pow_add]
          ring
        _ ≤ _ := by gcongr; exact tail hg hx (mem_Icc.mp hj).1
    _ ≤ radius X * (k * radius X ^ 2 * radius X ^ (k-3)) := by
      rw [sum_const,nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      exact mul_le_mul_of_nonneg_right (Nat.floor_le hr) (by positivity)
    _ = (k:ℝ) * radius X ^ k := by
      rw [show radius X ^ k = radius X ^ (k-3) * radius X ^ 3 by
        rw [← pow_add, Nat.sub_add_cancel hk]]
      ring

end
end GRHDeepExt
