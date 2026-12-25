module

public import GRHApplications.SingularRankin

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! # A uniform positive lower bound at the square-root cutoff -/

namespace GRHApplications
noncomputable section

open Finset GRHPillars

namespace Singular

/-- Each distinct prime divisor at least `b` pays for a factor of `b`.
There are at most `b` smaller primes. -/
theorem omega_power_bound (b : ℕ) (hb : 1 ≤ b) (m Q : ℕ) (hm : 0 < m) :
    b ^ omegaQ Q m ≤ b ^ b * m := by
  let P := (primesTo Q).filter (fun p : ℕ => (p : ℤ) ∣ (m : ℤ))
  have small : (P.filter (· < b)).card ≤ b :=
    (card_le_card (show P.filter (· < b) ⊆ range b from
      fun _ h => mem_range.mpr (mem_filter.mp h).2)).trans (card_range b).le
  have large : P.filter (fun p => ¬ p < b) ⊆ m.primeFactors := by
    intro p hp
    obtain ⟨hpQ, hpm⟩ := mem_filter.mp (mem_filter.mp hp).1
    exact Nat.mem_primeFactors.mpr
      ⟨(mem_filter.mp hpQ).2, Int.natCast_dvd_natCast.mp hpm, hm.ne'⟩
  have hprod : b ^ (P.filter (fun p => ¬ p < b)).card ≤ m := by
    rw [← prod_const]
    refine le_trans (prod_le_prod (g := id) (fun _ h => le_of_not_gt (mem_filter.mp h).2)) ?_
    exact Nat.le_of_dvd hm
      (dvd_trans (prod_dvd_prod_of_subset _ _ id large) (Nat.prod_primeFactors_dvd m))
  change b ^ P.card ≤ _
  rw [← card_filter_add_card_filter_not (s := P) (· < b), pow_add]
  exact Nat.mul_le_mul (pow_le_pow_right₀ hb small) hprod

/-- For `m ≤ 32 Q²`, the Rankin error is uniformly at most one half once
`Q` is sufficiently large. Raising both sides to the sixth power leaves one
factor of `Q` with which to absorb the constants. -/
theorem rankin_half :
    ∃ Q₀ : ℕ, 2 ≤ Q₀ ∧ ∀ Q : ℕ, Q₀ ≤ Q → ∀ m : ℕ, 0 < m → m ≤ 32 * Q^2 →
      21 * 3 ^ omegaQ Q m / Real.sqrt Q ≤ 1 / 2 := by
  have hb : ∃ B : ℕ, ∀ m Q : ℕ, 0 < m → (3 ^ omegaQ Q m : ℕ)^6 ≤ B * m := by
    refine ⟨(3^6)^(3^6 : ℕ), fun m Q hm => ?_⟩
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact omega_power_bound _ (by norm_num) m Q hm
  obtain ⟨B, hB⟩ := hb
  refine ⟨max 2 (42^6 * B * 32), le_max_left _ _, ?_⟩
  intro Q hQ m hm hmQ
  have hQ2 := (le_max_left _ _).trans hQ
  have hQ0 : (0 : ℝ) < Real.sqrt Q :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hnat : (42 * 3 ^ omegaQ Q m : ℕ) ^ 6 ≤ Q ^ 3 := by
    rw [mul_pow]
    calc
      _ ≤ 42^6 * (B * (32 * Q^2)) :=
        Nat.mul_le_mul_left _ ((hB m Q hm).trans (Nat.mul_le_mul_left _ hmQ))
      _ = 42^6 * B * 32 * Q^2 := by ring
      _ ≤ Q * Q^2 := Nat.mul_le_mul_right _ ((le_max_right _ _).trans hQ)
      _ = Q ^ 3 := by ring
  have hpow : (42 * 3 ^ omegaQ Q m : ℝ) ≤ Real.sqrt Q := by
    apply (pow_le_pow_iff_left₀ (by positivity) hQ0.le (by decide : (6:ℕ) ≠ 0)).mp
    rw [show 6 = 2 * 3 by rfl, pow_mul (Real.sqrt _), Real.sq_sqrt (Nat.cast_nonneg _)]
    exact_mod_cast hnat
  rw [div_le_div_iff₀ hQ0 (by norm_num)]
  linarith only [hpow]

/-- The binary coefficient for a reduced residue is constant over its modulus,
including the single residue modulo one. -/
theorem centre_sum (Q m : ℕ) :
    (∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (fun a => a.Coprime q),
      centre q a ^ 2 * phase (-(m:ℝ) * ((a:ℝ) / q))) =
    ∑ q ∈ Icc 1 Q, mq q ^ 2 * cq q m := by
  refine sum_congr rfl fun q hq => ?_
  have hq0 : 0 < q := (mem_Icc.mp hq).1
  rw [cq, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  have h := centre_moebius q a hq0
  dsimp only at h
  rw [(mem_filter.mp ha).2.gcd_eq_one, Nat.div_one] at h
  rw [h, mq, Int.cast_natCast, neg_mul]

end Singular

/-- A positive uniform lower bound for the truncated binary singular series
at every even target on a dyadic interval. -/
theorem singular_lower :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ m : ℕ, 4*N ≤ m → m ≤ 8*N → Even m →
      (1 : ℝ)/2 ≤ (∑ q ∈ Icc 1 (Nat.sqrt N), ∑ a ∈ (range q).filter (fun a => a.Coprime q),
        centre q a ^ 2 * phase (-(m:ℝ) * ((a:ℝ)/q))).re := by
  obtain ⟨Q₀, hQ₀, h⟩ := Singular.rankin_half
  refine ⟨Q₀^2, ?_⟩
  intro N hN m hl hu hm
  have hQ := Nat.le_sqrt'.mpr hN
  have hQ2 := hQ₀.trans hQ
  have hN0 : 0 < N := lt_of_lt_of_le (pow_pos (by omega : 0 < Q₀) 2) hN
  have hmQ : m ≤ 32 * (Nat.sqrt N)^2 := by
    have hle := Nat.lt_succ_sqrt N
    have hsq := Nat.mul_le_mul (by omega : N.sqrt.succ ≤ 2*N.sqrt)
      (by omega : N.sqrt.succ ≤ 2*N.sqrt)
    nlinarith only [hu, hle, hsq]
  rw [Singular.centre_sum]
  have hsmall := h _ hQ m (by omega) hmQ
  exact le_trans (by linarith only [hsmall]) (Singular.singular_series_lower m hm.natCast hQ2)

end
end GRHApplications
