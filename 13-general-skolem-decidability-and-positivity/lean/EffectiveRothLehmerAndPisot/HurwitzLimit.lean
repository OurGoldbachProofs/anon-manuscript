module
public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace EffectiveRothLehmerAndPisot

open Real Filter Topology
open scoped goldenRatio

noncomputable def fibError (n : ℕ) : ℝ :=
  |φ - (Nat.fib (n+1) : ℝ) / Nat.fib n|

theorem hurwitz_identity (n : ℕ) (hn : 0 < n) :
    fibError n * (Nat.fib n : ℝ)^2 = (1 - (ψ * |ψ|)^n) / √5 := by
  have hf : 0 < (Nat.fib n : ℝ) := by exact_mod_cast Nat.fib_pos.mpr hn
  have h : φ * Nat.fib n - (Nat.fib (n+1) : ℝ) = -(ψ ^ n) := by
    linarith only [fib_succ_sub_goldenRatio_mul_fib n]
  have u : φ * |ψ| = 1 := by
    rw [abs_of_neg goldenConj_neg, mul_neg, goldenRatio_mul_goldenConj, neg_neg]
  unfold fibError
  rw [show φ - (Nat.fib (n+1) : ℝ) / Nat.fib n = -(ψ ^ n) / Nat.fib n by
        rw [← h, sub_div, mul_div_cancel_right₀ _ hf.ne'], abs_div, abs_of_pos hf, abs_neg, abs_pow,
    div_mul_eq_mul_div, sq, ← mul_assoc, mul_div_cancel_right₀ _ hf.ne', coe_fib_eq,
    ← mul_div_assoc, mul_sub, mul_comm _ (φ ^ n), ← mul_pow, u, one_pow, mul_comm, ← mul_pow]

theorem hurwitz_limit :
    Tendsto (fun n => fibError n * (Nat.fib n : ℝ)^2) atTop (𝓝 (1 / √5)) := by
  have hc : |ψ| < 1 := by rw [abs_of_neg goldenConj_neg]; linarith [neg_one_lt_goldenConj]
  have ht : |ψ * (|ψ|)| < 1 := by
    rw [abs_mul, abs_abs]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) hc.le) hc
  have he := (tendsto_const_nhds (x := (1:ℝ))).sub
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one ht)
  rw [sub_zero] at he
  apply (he.div_const (√5)).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact (hurwitz_identity n hn).symm

theorem roth_wall {s c : ℝ} (hs : s < 2) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, 0 < Nat.fib n ∧ (Nat.fib (n+1)).Coprime (Nat.fib n) ∧
      fibError n < c * (Nat.fib n : ℝ) ^ (-s) := by
  have hf : Tendsto Nat.fib atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ tendsto_id
    filter_upwards [eventually_ge_atTop (5:ℕ)] with n hn using Nat.le_fib_self hn
  have hq : Tendsto (fun n => (Nat.fib n : ℝ) ^ (2-s)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hs)).comp (tendsto_natCast_atTop_atTop.comp hf)
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (hurwitz_limit.div_atTop hq).eventually (gt_mem_nhds hc)] with n hn he
  refine ⟨Nat.fib_pos.mpr hn, (Nat.fib_coprime_fib_succ n).symm, ?_⟩
  have hp : 0 < (Nat.fib n : ℝ) := by exact_mod_cast Nat.fib_pos.mpr hn
  change fibError n * (Nat.fib n : ℝ)^2 / (Nat.fib n : ℝ) ^ (2-s) < c at he
  rw [rpow_sub hp, rpow_two, div_div_eq_mul_div, mul_right_comm,
    mul_div_cancel_right₀ _ (by positivity)] at he
  rw [rpow_neg hp.le, ← div_eq_mul_inv, lt_div_iff₀ (by positivity)]
  exact he

theorem golden_interval : 16180339887 / 10^10 < φ ∧ φ < 16180339888 / 10^10 := by
  unfold goldenRatio
  constructor <;> nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num),
    Real.sqrt_nonneg 5]

#print axioms hurwitz_identity
#print axioms hurwitz_limit
#print axioms roth_wall
#print axioms golden_interval

end EffectiveRothLehmerAndPisot
