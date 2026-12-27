module
public import ZeroSumSliceRank.TensorProductBound

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

open Finset
namespace ZeroSumSliceRank

def seriesCost (q : ℕ) (x : ℚ) := ∑ i ∈ range q, x ^ i

theorem weighted_box {N : Type*} [Fintype N] [DecidableEq N] (d : N → ℕ)
    (t : ℕ) {x : ℚ} (hx : 0 < x) (hx' : x ≤ 1) :
    ((boxWords d t).card : ℚ) * x^t ≤ ∏ j, seriesCost (d j + 1) x := by
  unfold seriesCost
  rw [prod_univ_sum (fun j => range (d j + 1)) (fun _ i => x^i)]
  calc
    _ = ∑ _ ∈ boxWords d t, x^t := by simp
    _ ≤ ∑ w ∈ boxWords d t, ∏ i, x^(w i) := by
      apply sum_le_sum
      intro w hw
      rw [prod_pow_eq_pow_sum]
      exact pow_le_pow_of_le_one hx.le hx' (mem_filter.mp hw).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ =>
      prod_nonneg fun _ _ => by positivity

def Rate (q k : ℕ) (x b : ℚ) : Prop :=
  0 < x ∧ x ≤ 1 ∧ 0 ≤ b ∧ (seriesCost q x)^k ≤ b^k * x^(q-1)

theorem rate_bound {q k : ℕ} (hq : 0 < q) (hk : 0 < k) (n : ℕ)
    {x b : ℚ} (h : Rate q k x b) : (M q n k : ℚ) ≤ b^n := by
  obtain ⟨hx, hx', hb, hc⟩ := h
  have hs : 0 ≤ seriesCost q x := sum_nonneg fun _ _ => by positivity
  let t := n*(q-1)/k
  have e : (M q n k : ℚ) * x^t ≤ (seriesCost q x)^n := by
    simpa [M, t, Nat.sub_add_cancel hq] using weighted_box (fun _ : Fin n => q-1) t hx hx'
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hk.ne').mp
  apply le_of_mul_le_mul_right _ (show 0 < x^(n*(q-1)) by positivity)
  calc
    _ ≤ (M q n k : ℚ)^k * x^(k*t) := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx.le hx' (Nat.mul_div_le _ _))
        (by positivity)
    _ = ((M q n k : ℚ) * x^t)^k := by rw [mul_comm k, pow_mul, mul_pow]
    _ ≤ ((seriesCost q x)^n)^k := pow_le_pow_left₀ (by positivity) e _
    _ = ((seriesCost q x)^k)^n := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ (b^k * x^(q-1))^n := pow_le_pow_left₀ (by positivity) hc _
    _ = (b^n)^k * x^(n*(q-1)) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm k, mul_comm (q-1)]

theorem rate_three : Rate 3 3 (593/1000) (27552/10000) := by
  norm_num [Rate, seriesCost, sum_range_succ]

theorem rate_four : Rate 4 3 (657/1000) (36108/10000) := by
  norm_num [Rate, seriesCost, sum_range_succ]

theorem rate_five : Rate 5 3 (704/1000) (44616/10000) := by
  norm_num [Rate, seriesCost, sum_range_succ]

theorem rate_eight : Rate 8 3 (790/1000) (70016/10000) := by
  norm_num [Rate, seriesCost, sum_range_succ]

theorem rate_nine : Rate 9 3 (809/1000) (78462/10000) := by
  norm_num [Rate, seriesCost, sum_range_succ]

theorem rate_twenty_five : Rate 25 3 (921/1000) (213265/10000) := by
  norm_num [Rate, seriesCost, sum_range_succ]


theorem geometric_drop (m n : ℕ) {t : ℚ} (ht : 0 < t) (ht' : t < 1)
    (h : (3:ℚ)/4 ≤ t^n) (hm : m ≤ n) :
    t^m ≤ 1 - m*(3/4)*(1-t) := by
  have low : (m : ℚ)*(3/4) ≤ ∑ j ∈ range m, t^j := by
    have e := sum_le_sum (s := range m) (fun j hj =>
      h.trans (pow_le_pow_of_le_one ht.le ht'.le ((mem_range.mp hj).le.trans hm)))
    simpa using e
  have he := mul_le_mul_of_nonneg_right low (sub_nonneg.mpr ht'.le)
  rw [geom_sum_mul_neg] at he
  linarith

theorem strict_rate (q k : ℕ) (hq : 1 < q) (hk : 3 ≤ k) :
    ∃ x B : ℚ, Rate q k x B ∧ B < q := by
  let t : ℚ := 1 - 1/(4*(k*q : ℕ))
  have hpos : 0 < k*q := Nat.mul_pos (by omega) (by omega)
  have hn : (1:ℚ) ≤ ↑(k*q : ℕ) := by exact_mod_cast hpos
  have ht : 0 < t := sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  have ht' : t < 1 := sub_lt_self _ (by positivity)
  have bern (n : ℕ) : 1 - (n:ℚ)*(1-t) ≤ t^n := by
    have a := one_add_mul_le_pow (show (-2:ℚ) ≤ t-1 by linarith) n
    rw [add_sub_cancel] at a
    linarith
  have large : (3:ℚ)/4 ≤ t^(k*q) := by
    refine le_trans (le_of_eq ?_) (bern _)
    unfold t
    field_simp
    ring
  have small : seriesCost q (t^k) ≤
      q - (k:ℚ)*(q:ℚ)*↑(q-1 : ℕ)*(3/8)*(1-t) := by
    have e := sum_le_sum (s := range q) fun i hi => geometric_drop (k*i) (k*q)
      ht ht' large (Nat.mul_le_mul_left k (mem_range.mp hi).le)
    have ec := congrArg (Nat.cast : ℕ → ℚ) (sum_range_id_mul_two q)
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] at ec
    simp only [pow_mul, Nat.cast_mul, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
      ← sum_mul, ← mul_sum] at e
    unfold seriesCost
    refine e.trans (le_of_eq ?_)
    rw [mul_assoc (k:ℚ) (q:ℚ) _, ← ec]
    ring
  refine ⟨t^k, seriesCost q (t^k) / t^(q-1), ⟨by positivity,
    pow_le_one₀ ht.le ht'.le, div_nonneg (sum_nonneg fun _ _ => by positivity) (by positivity),
    le_of_eq ?_⟩, (div_lt_iff₀ (by positivity)).mpr ?_⟩
  · rw [div_pow, ← pow_mul, ← pow_mul, mul_comm (q-1), div_mul_cancel₀ _ (by positivity)]
  have hk' : (3:ℚ) ≤ k := by exact_mod_cast hk
  have hq' : (0:ℚ) < ↑(q-1 : ℕ) := by exact_mod_cast (by omega : 0 < q-1)
  have hgap := mul_pos (mul_pos (show (0:ℚ) < (k:ℚ)*(3/8)-1 by linarith)
    (mul_pos (show (0:ℚ) < q by positivity) hq')) (sub_pos.mpr ht')
  apply small.trans_lt
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (bern (q-1)) (by positivity))
  linarith

end ZeroSumSliceRank
