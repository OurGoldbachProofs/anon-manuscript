import CondensedAnalytic.LiquidTheory.Schatten
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.MeanInequalities

/-! Change of exponent on a finite set, including the endpoint ∞. -/
noncomputable section
open Module Finset Filter
open scoped ENNReal Topology
namespace CondensedAnalytic.LiquidTheory.Mixed
variable {p q : ℝ≥0∞} {n m : ℕ}

abbrev LSeq (p : ℝ≥0∞) := lp (fun _ : ℕ => ℝ) p
abbrev Euclid (n : ℕ) := EuclideanSpace ℝ (Fin n)
def rho (p : ℝ≥0∞) := p.toReal⁻¹

lemma rho_nonneg (p : ℝ≥0∞) : 0 ≤ rho p := inv_nonneg.mpr ENNReal.toReal_nonneg

lemma real_pos [Fact (1 ≤ p)] (h : p ≠ ∞) : 0 < p.toReal :=
  zero_lt_one.trans_le (by simpa using ENNReal.toReal_mono h (show 1 ≤ p from Fact.out))

lemma rho_le_one (p : ℝ≥0∞) [Fact (1 ≤ p)] : rho p ≤ 1 := by
  by_cases h : p = ∞
  · simp [h,rho]
  exact inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono h (show 1 ≤ p from Fact.out))

theorem norm_change {a b M : ℝ} (ha : 0 < a) (hb : a ≤ b) (hM : 0 ≤ M)
    {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (hs : ∑ i, c i ^ b ≤ M ^ b) :
    (∑ i, c i ^ a) ^ a⁻¹ ≤ (n:ℝ) ^ (a⁻¹ - b⁻¹) * M := by
  have hb' := ha.trans_le hb
  have he : 1 ≤ b/a := (one_le_div ha).mpr hb
  have hr := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg univ he
    (fun i _ => Real.rpow_nonneg (hc i) a)
  have hh : ∑ i, (c i ^ a) ^ (b / a) = ∑ i, c i ^ b := by
    exact sum_congr rfl fun i _ => by rw [← Real.rpow_mul (hc i),mul_div_cancel₀ _ ha.ne']
  rw [hh,card_univ,Fintype.card_fin] at hr
  have hu : 0 ≤ ∑ i, c i ^ a := sum_nonneg fun i _ => Real.rpow_nonneg (hc i) _
  apply (Real.rpow_le_rpow_iff (by positivity) (by positivity) hb').mp
  rw [← Real.rpow_mul (by positivity),inv_mul_eq_div, Real.mul_rpow (by positivity) hM,
    ← Real.rpow_mul (by positivity),sub_mul,inv_mul_cancel₀ hb'.ne',inv_mul_eq_div]
  exact hr.trans (mul_le_mul_of_nonneg_left hs (by positivity))

lemma sup_change {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M) {c : Fin n → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hs : ∀ i, c i ≤ M) :
    (∑ i, c i ^ a) ^ a⁻¹ ≤ (n:ℝ) ^ a⁻¹ * M := by
  have hu : 0 ≤ ∑ i, c i ^ a := sum_nonneg fun i _ => Real.rpow_nonneg (hc i) _
  apply (Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) ha).mpr
  rw [Real.mul_rpow (by positivity) hM, Real.rpow_inv_rpow (by positivity) ha.ne']
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    (sum_le_sum (s := univ) fun i _ => Real.rpow_le_rpow (hc i) (hs i) ha.le)

variable [Fact (1 ≤ p)]

theorem sample_bound {a : ℝ} (ha : 0 < a) (hap : p ≠ ∞ → a ≤ p.toReal)
    (e : Fin n ↪ ℕ) (x : LSeq p) :
    (∑ i, ‖x (e i)‖ ^ a) ^ a⁻¹ ≤ (n:ℝ) ^ (a⁻¹ - rho p) * ‖x‖ := by
  by_cases h : p = ∞
  · subst p
    simp only [rho, ENNReal.toReal_top, inv_zero, sub_zero]
    exact sup_change ha (norm_nonneg _) (fun _ => norm_nonneg _)
      (fun i => lp.norm_apply_le_norm ENNReal.top_ne_zero x _)
  apply norm_change ha (hap h) (norm_nonneg _) (fun _ => norm_nonneg _)
  rw [← sum_map univ e (fun i => ‖x i‖ ^ p.toReal)]
  exact lp.sum_rpow_le_norm_rpow (real_pos h) x _

theorem sample_one (e : Fin n ↪ ℕ) (x : LSeq p) :
    ∑ i, ‖x (e i)‖ ≤ (n:ℝ) ^ (1 - rho p) * ‖x‖ := by
  have he (h : p ≠ ∞) : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono h (show 1 ≤ p from Fact.out)
  simpa only [Real.rpow_one,inv_one] using sample_bound zero_lt_one he e x

end CondensedAnalytic.LiquidTheory.Mixed
