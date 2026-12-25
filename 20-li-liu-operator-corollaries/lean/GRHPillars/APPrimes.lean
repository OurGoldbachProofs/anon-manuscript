module

/- Ported from GRHClassical (Apache-2.0) with new module paths and namespace. -/

public import GRHPillars.APProjection

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars
noncomputable section
open Finset ArithmeticFunction
open scoped Classical

/-- Chebyshev's prime sum over the given residue class. -/
def progressionTheta (q c x : ℕ) : ℝ :=
  ∑ p ∈ Ioc 0 x with p.Prime ∧ p % q = c % q, Real.log p

theorem progressionTheta_one (x : ℕ) : progressionTheta 1 0 x = Chebyshev.theta x := by
  simp [progressionTheta, Chebyshev.theta, Nat.mod_one]

theorem ap_prime_power_error (q c x : ℕ) :
    |progressionMass q c x - progressionTheta q c x| ≤
      Chebyshev.psi x - Chebyshev.theta x := by
  have eq : Icc 1 x = Ioc 0 x := by
    ext n
    simp only [mem_Icc, mem_Ioc]
    omega
  rw [← Real.norm_eq_abs, Chebyshev.psi_sub_theta_eq_sum_not_prime,
    Nat.floor_natCast, progressionMass, progressionTheta, eq]
  simp_rw [sum_filter, ← sum_sub_distrib, ite_and]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  split_ifs <;> simp [*, vonMangoldt_apply_prime, abs_of_nonneg]

theorem theta_ap_uniform {D : ℝ} (h : CharacterBound D)
    (N q c x : ℕ) (hN : 4 ≤ N) (hq : 1 ≤ q) (hqN : q ≤ N)
    (hc : c.Coprime q) (hx : x ≤ N) :
    |progressionTheta q c x - (x : ℝ) / q.totient| ≤
      (D + 2) * Real.sqrt N * Real.log (3 * (N : ℝ)) ^ 2 := by
  have hNr : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog := one_le_log (show 4 ≤ 3 * (N : ℝ) by linarith)
  have hpow : Chebyshev.psi x - Chebyshev.theta x ≤
      2 * Real.sqrt N * Real.log (3 * (N : ℝ)) ^ 2 := by
    rcases eq_or_ne x 0 with rfl | h0
    · simp only [Nat.cast_zero, Chebyshev.psi_zero, Chebyshev.theta_zero, sub_zero]
      positivity
    have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
    refine (Chebyshev.psi_sub_theta_le hx1).trans ?_
    have hxl := Real.log_nonneg hx1
    have hxn : (x : ℝ) ≤ N := by exact_mod_cast hx
    apply mul_le_mul _ _ hxl (by positivity)
    · gcongr
    · exact (Real.log_le_log (by linarith : (0 : ℝ) < x) (show (x : ℝ) ≤ 3 * N by linarith)).trans
        (by nlinarith)
  rw [add_mul, add_mul, add_comm]
  refine (abs_sub_le _ (progressionMass q c x) _).trans (add_le_add ?_
    (psi_ap_uniform h N q c x hN hq hqN hc hx))
  rw [abs_sub_comm]
  exact (ap_prime_power_error q c x).trans hpow

theorem theta_ap {D : ℝ} (h : CharacterBound D) (x q c : ℕ)
    (hx : 4 ≤ x) (hq : 1 ≤ q) (hqx : q ≤ x) (hc : c.Coprime q) :
    |progressionTheta q c x - (x : ℝ) / q.totient| ≤
      (D + 2) * Real.sqrt x * Real.log (3 * (x : ℝ)) ^ 2 :=
  theta_ap_uniform h x q c x hx hq hqx hc le_rfl

theorem theta_short_scale {D : ℝ} (h : CharacterBound D) (hd : 0 < D) {x t : ℕ}
    (hx : 4 ≤ x) (ht : t ≤ 2 * x) :
    |Chebyshev.theta t - (t : ℝ)| ≤
      32 * (D + 2) * Real.sqrt x * Real.log x ^ 2 := by
  have H := theta_ap_uniform h (2*x) 1 0 t (by omega) (by omega) (by omega)
    (by decide) ht
  rw [progressionTheta_one, Nat.totient_one, Nat.cast_one, div_one] at H
  have hxr : (4 : ℝ) ≤ x := by exact_mod_cast hx
  have hs : Real.sqrt (2 * (x : ℝ)) ≤ 2 * Real.sqrt x := by
    rw [Real.sqrt_mul (by norm_num)]
    gcongr
    norm_num [Real.sqrt_le_iff]
  have hl : Real.log (3 * (2 * (x : ℝ))) ≤ 4 * Real.log x := by
    have h1 := log_three_mul_le (show 4 ≤ 2 * (x : ℝ) by linarith)
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith)] at h1
    linarith [Real.log_le_log (show (0 : ℝ) < 2 by norm_num) (show 2 ≤ (x : ℝ) by linarith)]
  refine H.trans ?_
  push_cast
  calc
    _ ≤ (D + 2) * (2 * Real.sqrt x) * (4 * Real.log x) ^ 2 := by
      have : 0 ≤ Real.log (3 * (2 * (x : ℝ))) := Real.log_nonneg (by linarith)
      gcongr
    _ = _ := by ring

theorem prime_short_interval {D : ℝ} (h : CharacterBound D) (hd : 0 < D) (x k : ℕ)
    (hx : 4 ≤ x) (hk : (64 * (D + 2) + 1) * Real.sqrt x * Real.log x ^ 2 ≤ (k : ℝ)) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + k := by
  by_cases hlong : x ≤ k
  · obtain ⟨p, hp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul x (by omega)
    exact ⟨p, hp, hp1, by omega⟩
  have hxr : (4 : ℝ) ≤ x := by exact_mod_cast hx
  have hp : 0 < Real.sqrt x * Real.log x ^ 2 := by
    have : 0 < Real.log x := lt_of_lt_of_le zero_lt_one (one_le_log hxr)
    positivity
  have ht : Chebyshev.theta x < Chebyshev.theta (x+k : ℕ) := by
    have h1 := (abs_le.mp (theta_short_scale h hd hx (show x ≤ 2 * x by omega))).2
    have h2 := (abs_le.mp (theta_short_scale h hd hx (show x + k ≤ 2 * x by omega))).1
    rw [Nat.cast_add] at h2 ⊢
    linarith
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log] at ht
  have hsub : ¬ Nat.primesLE (x+k) ⊆ Nat.primesLE x := by
    intro hs
    rw [Subset.antisymm hs (Nat.primesLE_mono (Nat.le_add_right x k))] at ht
    exact lt_irrefl _ ht
  obtain ⟨p, hpx, hpy⟩ := Finset.not_subset.mp hsub
  rw [Nat.mem_primesLE] at hpx hpy
  exact ⟨p, hpx.2, lt_of_not_ge fun e => hpy ⟨e, hpx.2⟩, hpx.1⟩

theorem primeCounting_short_interval {D : ℝ} (h : CharacterBound D) (hd : 0 < D) (x k : ℕ)
    (hx : 4 ≤ x) (hk : (64 * (D + 2) + 1) * Real.sqrt x * Real.log x ^ 2 ≤ (k : ℝ)) :
    0 < Nat.primeCounting (x + k) - Nat.primeCounting x := by
  obtain ⟨p, hp, hp1, hp2⟩ := prime_short_interval h hd x k hx hk
  apply Nat.sub_pos_of_lt
  rw [ ← Nat.primesLE_card_eq_primeCounting,
    ← Nat.primesLE_card_eq_primeCounting]
  apply card_lt_card
  apply (ssubset_iff_of_subset (Nat.primesLE_mono (Nat.le_add_right x k))).mpr
  exact ⟨p, Nat.mem_primesLE.mpr ⟨hp2, hp⟩, fun hpx =>
    hp1.not_ge (Nat.mem_primesLE.mp hpx).1⟩

end
end GRHPillars
