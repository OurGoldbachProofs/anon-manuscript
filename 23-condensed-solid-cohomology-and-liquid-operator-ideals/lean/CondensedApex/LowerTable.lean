import CondensedDeepExt.PriceMixture

/-! Exact rational upper certificates with independently varying real weights. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace CondensedApex.Rejection
open CondensedDeepExt.Mixture
open CondensedAnalytic.LiquidTheory.Price 
open Finset

abbrev ListN := ℕ → ℕ

def decode (d : ListN) : Table := fun i j => ((d i / 9^j % 9 : ℕ) : ℤ) - 4

def major (n : ℕ) (r : ListN) (U : Table) (k : ℕ) :=
  total (fun i => (r i+1)^2 * (U k i).natAbs) n

def passes (n b : ℕ) (p q : ListN) (Y X : Table) (u : ListN) :=
  countAll (fun k => decide (major n p Y k * major n q X k ≤ u k ^ 3)) n &&
    decide (10^20 * (total u n)^3 < b * (total p n * total q n)^2)

noncomputable section

def box (n : ℕ) (r : ListN) (x : ℕ → ℝ) :=
  ∀ i < n, (r i : ℝ) ≤ x i ∧ x i ≤ r i+1

def Reject (n b : ℕ) (H : Table) (p q : ListN) : Prop :=
  ∀ x y : ℕ → ℝ, box n p x → box n q y →
    ∃ U V : ℕ → ℕ → ℝ, (∀ i < n, ∀ j < n, (∑ k ∈ range n, U k i * V k j) =
      (x i)^2 * (y j)^2 * H i j) ∧
    cost n U V ^ 3 < (b:ℝ)/10^20 * ((∑ i ∈ range n, x i)*(∑ i ∈ range n, y i))^2

def applyWeight (x : ℕ → ℝ) (U : Table) (k i : ℕ) := x i ^ 2 * U k i

lemma side_bound {n : ℕ} {r : ListN} {x : ℕ → ℝ}
    (h : box n r x) (U : Table) (k : ℕ) :
    ∑ i ∈ range n, |applyWeight x U k i| ≤ (major n r U k : ℝ) := by
  rw [major,total_eq_sum,Nat.cast_sum]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨hl,hu⟩ := h i (mem_range.mp hi)
  rw [applyWeight,abs_mul,abs_of_nonneg (sq_nonneg _),Nat.cast_mul,Nat.cast_pow,
    Nat.cast_add,Nat.cast_one,Nat.cast_natAbs,Int.cast_abs]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ ((Nat.cast_nonneg _).trans hl) hu _) (abs_nonneg _)

theorem boxes {n b : ℕ} {H Y X : Table} {p q u : ListN}
    (he : correct n H Y X = true)
    (hc : passes n b p q Y X u = true) : Reject n b H p q := by
  intro x y hx hy
  refine ⟨applyWeight x Y,applyWeight y X,?_,?_⟩
  · intro i hi j hj
    unfold correct at he
    have hr := all_spec he hi
    have hw := all_spec hr hj
    rw [beq_iff_eq,total_eq_sum] at hw
    rw [← hw,Int.cast_sum,Finset.mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [applyWeight,applyWeight,Int.cast_mul]
    ring
  rw [passes,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hk : cost n (applyWeight x Y) (applyWeight y X) ≤ ((total u n : ℕ) : ℝ) := by
    rw [cost,total_eq_sum,Nat.cast_sum]
    refine sum_le_sum fun k h => ?_
    apply (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.mp
    rw [root_cube (by positivity)]
    refine (mul_le_mul (side_bound hx Y k) (side_bound hy X k) (by positivity)
      (by positivity)).trans ?_
    exact_mod_cast of_decide_eq_true (all_spec hc.1 (mem_range.mp h))
  have hu : (10:ℝ)^20 * ((total u n : ℕ) : ℝ)^3 <
      b * (((total p n : ℕ) : ℝ) * ((total q n : ℕ) : ℝ))^2 := by exact_mod_cast hc.2
  have lo : ((total p n : ℕ) : ℝ) ≤ ∑ i ∈ range n, x i := by
    rw [total_eq_sum,Nat.cast_sum]
    exact sum_le_sum fun i hi => (hx i (mem_range.mp hi)).1
  have hi : ((total q n : ℕ) : ℝ) ≤ ∑ i ∈ range n, y i := by
    rw [total_eq_sum,Nat.cast_sum]
    exact sum_le_sum fun i hv => (hy i (mem_range.mp hv)).1
  have hs := pow_le_pow_left₀ (by positivity)
    (mul_le_mul lo hi (by positivity) ((Nat.cast_nonneg _).trans lo)) 2
  refine ((Odd.strictMono_pow (by decide : Odd 3)).monotone hk).trans_lt ?_
  linarith only [hu,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) b)]

end
end CondensedApex.Rejection
