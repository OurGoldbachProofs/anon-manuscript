module

/- The density estimate uses GRHCanon.PrimitiveMertens (Apache-2.0). -/
public import GRHSynthesisV2.RootMass

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHSynthesisV2.RootSieve
noncomputable section
open Real Finset GRHCanon.RootSieve
open scoped Classical

variable {S T : Finset ℕ} {x y z : ℝ}

/-- Each omitted prime costs at most twice its mean in logarithmic mass. -/
theorem local_factor {i : ℕ} (hi : i.Prime) :
    1 + 1 / ((i:ℝ)-1) ≤ exp (2 * (log i / i)) := by
  rcases hi.eq_two_or_odd with rfl|ho
  · norm_num
    rw [show 2 * (log 2 / 2) = log 2 by ring,exp_log (by norm_num)]
  have hi3 : (3:ℝ) ≤ i := by exact_mod_cast (show 3 ≤ i by have := hi.two_le; omega)
  have h0 : 0 < (i:ℝ) := by linarith
  have h1 : 0 < (i:ℝ)-1 := by linarith
  have hlog : 1 ≤ log i := (le_log_iff_exp_le h0).mpr (by linarith [exp_one_lt_d9])
  refine (le_trans ?_ (add_one_le_exp _))
  rw [add_comm]
  gcongr
  rw [← mul_div_assoc, div_le_div_iff₀ h1 h0]
  linarith only [hi3,mul_le_mul_of_nonneg_right hlog h1.le]

theorem lift_first (hs : ∀ i ∈ S, Nat.Prime i) (ht : ∀ i ∈ T, Nat.Prime i)
    (hd : Disjoint S T) (hz : 0 ≤ z) :
    first (S ∪ T) z ≤ exp (2 * meanCost T) * first S z := by
  induction T using Finset.induction_on with
  | empty => simp [meanCost]
  | @insert i T hi ih =>
    obtain ⟨ha,hd⟩ := disjoint_insert_right.mp hd
    have hp := ht i (mem_insert_self _ _)
    have h₁ : (1:ℝ) < i := by exact_mod_cast hp.one_lt
    have h₂ : 0 ≤ 1 / ((i:ℝ)-1) := div_nonneg zero_le_one (sub_nonneg.mpr h₁.le)
    have ht' : ∀ j ∈ T, Nat.Prime j := fun j hj => ht j (mem_insert_of_mem hj)
    have hu : ∀ j ∈ S ∪ T, Nat.Prime j := fun j hj => (mem_union.mp hj).elim (hs j) (ht' j)
    have ha' : i ∉ S ∪ T := fun h => (mem_union.mp h).elim ha hi
    have he := ih ht' hd
    rw [union_insert,meanCost,sum_insert hi,mul_add,exp_add,mul_assoc]
    refine le_trans ?_ (mul_le_mul (local_factor hp) he (hz.trans (first_lower hu hz)) (exp_pos _).le)
    rw [add_mul,one_mul,first,first,sum_powerset_insert ha',mul_sum]
    refine add_le_add le_rfl (sum_le_sum fun U hU => ?_)
    have h : i ∉ U := fun h => ha' (mem_powerset.mp hU h)
    have hc : cap z (insert i U) ≤ cap z U :=
      sub_nonneg.mp (diff_bounds ha' z hU).1
    have hv := (var_pos hu hU).le
    rw [variance, prod_insert h, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hv) h₂

theorem complete_mean (hx : 0 ≤ x) : meanCost (primes x) ≤ x + 7/5 := by
  let n := ⌊exp x⌋₊
  have hn : 1 ≤ n := (Nat.one_le_floor_iff _).mpr (one_le_exp hx)
  have h₀ : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hs : ∀ i ∈ primes x, Nat.Prime i := fun _ hi => (mem_primes.mp hi).1
  have hc : cost (primes x) ≤ log 4 * n := by
    rw [show cost (primes x) = Chebyshev.theta n from
      (Chebyshev.theta_eq_sum_primesLE_log n).symm]
    exact Chebyshev.theta_le_log4_mul_x h₀.le
  have h4 : log 4 ≤ 7/5 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
    push_cast
    linarith [log_two_lt_d9]
  have hlog : log n ≤ x := (log_le_iff_le_exp h₀).mpr (Nat.floor_le (exp_pos _).le)
  apply (mul_le_mul_iff_right₀ h₀).mp
  linarith only [hc, meanCost_le hs n, mul_le_mul_of_nonneg_right h4 h₀.le,
    mul_le_mul_of_nonneg_left hlog h₀.le]

theorem tail_mean (hs : ∀ i ∈ S, Nat.Prime i) (hx : 1 ≤ x) :
    exp x * meanCost (S \ primes x) ≤ (S.card : ℝ) * x := by
  have h₀ : 0 < exp x := exp_pos _
  rw [meanCost,mul_sum]
  calc
    _ ≤ ∑ _ ∈ S \ primes x, x := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨hu,hv⟩ := mem_sdiff.mp hi
      have hp := hs i hu
      have hi' : (0:ℝ) < i := Nat.cast_pos.mpr hp.pos
      have hl : exp x < i := (lt_log_iff_exp_lt hi').mp
        (lt_of_not_ge fun h => hv (mem_primes.mpr ⟨hp,h⟩))
      have hh := log_le_sub_one_of_pos (by positivity : 0 < i / exp x)
      rw [log_div hi'.ne' h₀.ne',log_exp,le_sub_iff_add_le,le_div_iff₀ h₀] at hh
      rw [← mul_div_assoc, div_le_iff₀ hi']
      linarith only [hh, mul_le_mul_of_nonneg_left hl.le (sub_nonneg.mpr hx)]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset)) (by linarith)

theorem euler_bounds : 5/2 ≤ exp 1 ∧ exp 1 ≤ 11/4 :=
  ⟨by linarith [exp_one_gt_d9],by linarith [exp_one_lt_d9]⟩

theorem prepare_level (hs : ∀ i ∈ S, Nat.Prime i) :
    let k := (S.card : ℝ) + 1
    let y := 2 + log k
    let x := 1 + log k + log y
    2 ≤ y ∧ y/2 ≤ x ∧ exp x = exp 1 * k * y ∧
      meanCost S + meanCost (primes x \ S) ≤ x + 2 := by
  intro k y x
  have hk : 1 ≤ k := by unfold k; simp
  have hk₀ : 0 < k := by linarith
  have hy : 2 ≤ y := le_add_of_nonneg_right (log_nonneg hk)
  have hy₀ : 0 < y := by linarith
  have he : exp x = exp 1 * k * y := by rw [show x = 1 + log k + log y from rfl,
      exp_add,exp_add,exp_log hy₀,exp_log hk₀]
  have hxy : y/2 ≤ x := by
    unfold x
    linarith only [show y = 2 + log k from rfl, hy,log_nonneg (by linarith : 1 ≤ y)]
  have hx : 1 ≤ x := by linarith
  refine ⟨hy,hxy,he,?_⟩
  have hr : x ≤ 3/2*y := by
    have h := log_le_sub_one_of_pos (by positivity : 0 < y/2)
    rw [log_div hy₀.ne' (by norm_num)] at h
    unfold x
    linarith only [show y = 2 + log k from rfl,log_two_lt_d9,h]
  have ht : meanCost (S \ primes x) ≤ 3/5 := by
    apply (mul_le_mul_iff_right₀ (exp_pos x)).mp
    refine (tail_mean hs hx).trans ?_
    rw [he]
    calc
      _ ≤ k * (3/2 * y) := mul_le_mul (by unfold k; linarith) hr (by linarith) hk₀.le
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right euler_bounds.1 (mul_nonneg hk₀.le hy₀.le)]
  have he' : meanCost S + meanCost (primes x \ S) =
      meanCost (primes x) + meanCost (S \ primes x) := by
    unfold meanCost
    rw [← sum_union (disjoint_sdiff_self_right), ← sum_union (disjoint_sdiff_self_right)]
    simp [union_comm]
  rw [he']
  linarith only [complete_mean (show 0 ≤ x by linarith),ht]

end
end GRHSynthesisV2.RootSieve
