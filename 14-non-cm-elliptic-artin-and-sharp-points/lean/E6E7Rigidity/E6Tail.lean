import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7000
namespace E6Tail
open Real Finset
theorem tail : 4*13^6*exp (-30*π) < 1/(10:ℝ)^33 := by
  have hpi : 93 < 30*π := by linarith [pi_gt_d20]
  have he : (2.718:ℝ)^93 < exp (30*π) := by
    have h : (2.718:ℝ)^93 ≤ exp 1^93 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
    rw [← exp_nat_mul] at h
    simp only [Nat.cast_ofNat,mul_one] at h
    exact h.trans_lt (exp_lt_exp.mpr hpi)
  rw [neg_mul,exp_neg,← div_eq_mul_inv,div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem packingStep (n : ℕ) :
    (13+2*((n:ℝ)+1))^6 * exp (-(30+(n+1))*π) ≤
      (13+2*(n:ℝ))^6 * exp (-(30+n)*π)/2 := by
  have he : 2*(15/13:ℝ)^6 ≤ exp π := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
      (by linarith [exp_one_gt_d9] : (2.7:ℝ) ≤ exp 1) 3
    rw [← exp_nat_mul] at h
    norm_num at h
    linarith [(exp_lt_exp.mpr pi_gt_three)]
  have h := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 13+2*(n+1:ℝ))
    (show 13+2*(n+1:ℝ) ≤ (15/13)*(13+2*n) by linarith) 6
  rw [mul_pow] at h
  rw [show -(30+(n+1:ℝ))*π=-(30+n)*π-π by ring,exp_sub,← mul_div_assoc]
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right he
    (by positivity : (0:ℝ) ≤ (13+2*(n:ℝ))^6 * exp (-(30+n)*π)),
    mul_le_mul_of_nonneg_right h (exp_pos (-(30+n)*π)).le]

theorem boundSeries (x : ℝ) (hx : 0 ≤ x) (k : ℕ) (hk : 2*x ≤ k+1) (n : ℕ) :
    x^(n+k) / (n+k).factorial ≤ (x^k / k.factorial)*(1/2:ℝ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ,
      ← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℝ) ≤ 1/2))
    rw [mul_comm (x^(n+k)),mul_comm (x^_ / _ : ℝ) (1/2),← mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    have h : 2*x ≤ (n:ℝ)+k+1 := by linarith
    linarith only [mul_le_mul_of_nonneg_right h
      (by positivity : 0 ≤ x^(n+k)*((n+k).factorial:ℝ))]

theorem taylor (x : ℝ) (hx : 0 ≤ x) (k : ℕ) (hk : 2*x ≤ k+1) :
    (∑ i ∈ range (k+1), x^i / i.factorial) ≤ exp x ∧
    exp x ≤ (∑ i ∈ range (k+1), x^i / i.factorial) + x^k/k.factorial := by
  refine ⟨sum_le_exp_of_nonneg hx _,?_⟩
  have hs : Summable (fun n : ℕ => x^n / n.factorial) :=
    summable_of_sum_range_le (fun n => by positivity) (fun n => sum_le_exp_of_nonneg hx n)
  have ht := (summable_nat_add_iff k).mpr hs
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left (x^k/k.factorial)
  have e := ht.tsum_le_tsum (boundSeries x hx k hk) hg.summable
  rw [hg.tsum_eq] at e
  rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
  dsimp only
  rw [← hs.sum_add_tsum_nat_add k,
    sum_range_succ]
  linarith

theorem fortieth (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 11) :
    (∑ i ∈ range 41, x^i / i.factorial) ≤ exp x ∧
    exp x ≤ (∑ i ∈ range 41, x^i / i.factorial)+x^40/((40:ℕ).factorial:ℝ) :=
  taylor x hx 40 (by norm_num; linarith)

end E6Tail

#print axioms E6Tail.tail
#print axioms E6Tail.packingStep
#print axioms E6Tail.boundSeries
#print axioms E6Tail.taylor
#print axioms E6Tail.fortieth
