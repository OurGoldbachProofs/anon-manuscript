import CondensedDeepExt.PriceMixture

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
namespace CondensedFrontier.LowerPowers
open CondensedDeepExt.Mixture CondensedAnalytic.LiquidTheory.Price Finset

def bits (i : ℕ) := i%2 + i/2%2 + i/4%2

def cap (i : ℕ) :=
  if bits i = 0 then 100000000 else
  if bits i = 1 then 41278120 else
  if bits i = 2 then 17038832 else 7033310

def side (n : ℕ) (Y : Table) (k : ℕ) :=
  total (fun i => cap i * (Y k i).natAbs) n

def check (n : ℕ) (Y X : Table) (u : ℕ → ℕ) :=
  countAll (fun k => decide (side n Y k * side n X k * 100000000 ≤ u k ^ 3)) n

noncomputable section

def factor (t : ℝ) (Y : Table) (k i : ℕ) := (Y k i : ℝ)*t^(2*bits i)

def witness (t b : ℝ) (n p : ℕ) : Prop :=
  ∃ Y X : ℕ → ℕ → ℝ,
    (∀ i < n, ∀ j < n, (∑ k ∈ range n, Y k i * X k j) =
      t^(2*bits i) * t^(2*bits j) * walsh i j) ∧
    cost n Y X ^ 3 < b*(1+t)^(4*p)

lemma cap_le {i : ℕ} (hi : i < 8) {t : ℝ} (hl : 0 ≤ t)
    (hu : t ≤ 64248050/100000000) :
    100000000 * t^(2*bits i) ≤ (cap i : ℝ) := by
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hu _) (by norm_num)).trans ?_
  interval_cases i <;> norm_num [cap,bits]

lemma weighted_mass {n : ℕ} (hn : n ≤ 8) (Y : Table) (k : ℕ)
    {t : ℝ} (hl : 0 ≤ t) (hu : t ≤ 64248050/100000000) :
    100000000*(∑ i ∈ range n, |factor t Y k i|) ≤ (side n Y k : ℝ) := by
  rw [side,total_eq_sum,Nat.cast_sum,Finset.mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [factor,abs_mul,abs_of_nonneg (pow_nonneg hl _),Nat.cast_mul,
    Nat.cast_natAbs,Int.cast_abs]
  linarith only [mul_le_mul_of_nonneg_right (cap_le ((mem_range.mp hi).trans_le hn) hl hu)
    (abs_nonneg (Y k i : ℝ))]

lemma costs {n : ℕ} (hn : n ≤ 8) {Y X : Table} {u : ℕ → ℕ}
    (hc : check n Y X u = true)
    {t : ℝ} (hl : 0 ≤ t) (hu : t ≤ 64248050/100000000) :
    100000000 * cost n (factor t Y) (factor t X) ≤ ((total u n : ℕ) : ℝ) := by
  rw [cost,Finset.mul_sum,total_eq_sum,Nat.cast_sum]
  refine sum_le_sum fun k hk => ?_
  unfold check at hc
  have ht := of_decide_eq_true (all_spec hc (mem_range.mp hk))
  have hi : (side n Y k : ℝ) * (side n X k : ℝ) * 100000000 ≤ (u k : ℝ)^3 :=
    by exact_mod_cast ht
  have ha := mul_le_mul (weighted_mass hn Y k hl hu) (weighted_mass hn X k hl hu)
    (by positivity) (by positivity)
  apply (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.mp
  rw [mul_pow,root_cube (by positivity)]
  linarith only [ha,hi]

theorem certify {n p : ℕ} (hn : n ≤ 8) {Y X : Table} {u : ℕ → ℕ} {b : ℝ}
    (hb : 0 ≤ b) (he : correct n walsh Y X = true)
    (hc : check n Y X u = true)
    (hd : (((total u n : ℕ) : ℝ)/100000000)^3 <
      b*(1+64248049/100000000)^(4*p))
    {t : ℝ} (hl : 64248049/100000000 ≤ t) (hu : t ≤ 64248050/100000000) :
    witness t b n p := by
  refine ⟨factor t Y,factor t X,?_,?_⟩
  · intro i hi j hj
    unfold correct at he
    have hl₁ := all_spec he hi
    have hw := all_spec hl₁ hj
    rw [beq_iff_eq,total_eq_sum] at hw
    rw [← hw, Int.cast_sum,Finset.mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [factor,factor,Int.cast_mul]
    ring
  have hf := costs hn hc (show 0 ≤ t by linarith only [hl]) hu
  have hk : cost n (factor t Y) (factor t X) ≤ ((total u n : ℕ) : ℝ)/100000000 := by
    linarith only [hf]
  exact ((Odd.strictMono_pow (by decide : Odd 3)).monotone hk).trans_lt
    (hd.trans_le (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (add_le_add_right hl _) _) hb))

end

end CondensedFrontier.LowerPowers
