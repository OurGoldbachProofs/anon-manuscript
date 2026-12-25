module

public import GRHApplications.LinnikInterval

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApplications

open GRHPillars
noncomputable section

namespace Linnik

/-- For odd numbers it suffices to check p ≤ (p - 1)² at each prime. -/
theorem le_totient_sq_of_odd (n : ℕ) (hn : Odd n) : n ≤ n.totient^2 := by
  induction n using Nat.recOnMul with
  | zero => simp
  | one => simp
  | prime p hp =>
    rw [Nat.totient_prime hp]
    have hodd := Nat.odd_iff.mp hn
    have h : 3 ≤ p := by have := hp.two_le; omega
    nlinarith only [show p = (p-1) + 1 by omega, show 2 ≤ p-1 by omega]
  | mul a b ha hb =>
    obtain ⟨h₁, h₂⟩ := Nat.odd_mul.mp hn
    refine (Nat.mul_le_mul (ha h₁) (hb h₂)).trans ?_
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (Nat.totient_super_multiplicative a b) _

/-- The loss at the prime 2 occurs only once. -/
theorem le_two_totient_sq (n : ℕ) : n ≤ 2 * n.totient ^ 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · exact Nat.zero_le _
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | h
    · have hk := ih k (by omega)
      rw [← two_mul]
      rcases Nat.even_or_odd k with hke | hko
      · rw [Nat.totient_two_mul_of_even hke, mul_pow]
        omega
      · rw [Nat.totient_two_mul_of_odd hko]
        exact Nat.mul_le_mul_left _ (le_totient_sq_of_odd k hko)
    · have := le_totient_sq_of_odd n h
      omega

/-- Concrete witnesses for the small moduli. Residue representatives need not be reduced. -/
theorem small_moduli (a : ℕ) :
    (2).Prime ∧ 2 % 1 = a % 1 ∧
    (a.Coprime 2 → (3).Prime ∧ 3 % 2 = a % 2) ∧
    (a.Coprime 3 → ∃ p ∈ ({2,7} : Finset ℕ), p.Prime ∧ p % 3 = a % 3) := by
  refine ⟨Nat.prime_two, by simp [Nat.mod_one], ?_, ?_⟩
  · intro ha
    have h : a % 2 ≠ 0 := fun e =>
      (Nat.prime_two.coprime_iff_not_dvd.mp ha.symm) (Nat.dvd_of_mod_eq_zero e)
    exact ⟨Nat.prime_three, by omega⟩
  · intro ha
    have h : a % 3 ≠ 0 := fun e =>
      (Nat.prime_three.coprime_iff_not_dvd.mp ha.symm) (Nat.dvd_of_mod_eq_zero e)
    by_cases h' : a % 3 = 2
    · exact ⟨2, by simp, Nat.prime_two, by omega⟩
    · exact ⟨7, by simp, Nat.prime_seven, by omega⟩

end Linnik

/-- An explicit constant in the totient bound. In fact we can demand p > q. -/
theorem proved_grh_linnik_totient_bound (hg : PrimitiveGRH) (q a : ℕ)
    (hq : 1 ≤ q) (ha : a.Coprime q) :
    ∃ p : ℕ, p.Prime ∧ p % q = a % q ∧ q < p ∧
      (p : ℝ) ≤ 4 * 10^50 * (q.totient : ℝ)^2 * Real.log (3 * (q : ℝ))^4 := by
  have h1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  let s := (q.totient : ℝ) * Real.log (3 * (q : ℝ))^2
  have h2 : (q.totient : ℝ) ≤ s :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (Linnik.one_le_log_three_mul h1))
  have h3 : (q : ℝ) ≤ 2 * s^2 := by
    refine le_trans (b := 2 * (q.totient : ℝ)^2) ?_ (by gcongr)
    exact_mod_cast Linnik.le_two_totient_sq q
  have h4 : Real.sqrt q ≤ 2 * s := Real.sqrt_le_iff.mpr
    ⟨by unfold s; positivity, by nlinarith only [h3, sq_nonneg s]⟩
  obtain ⟨p, hp, hc, hl, hu⟩ := proved_prime_ap_interval hg q q a
    (10^50 * s * (Real.sqrt q + s)) h1 hq le_rfl ha le_rfl
  refine ⟨p, hp, hc, Nat.cast_lt.mp hl, hu.trans ?_⟩
  calc
    _ ≤ 2 * s^2 + 10^50 * s * (2 * s + s) := by
      have hs : 0 ≤ s := by unfold s; positivity
      gcongr
    _ ≤ 4 * 10^50 * s^2 := by linarith only [sq_nonneg s]
    _ = _ := by unfold s; ring

theorem proved_grh_linnik_totient (hg : PrimitiveGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ q a : ℕ, 1 ≤ q → a.Coprime q →
      ∃ p : ℕ, p.Prime ∧ p % q = a % q ∧
        (p : ℝ) ≤ C * (q.totient : ℝ)^2 * Real.log (3 * (q : ℝ))^4 := by
  refine ⟨4 * 10^50, by norm_num, ?_⟩
  intro q a hq ha
  obtain ⟨p, hp, hc, _, hu⟩ := proved_grh_linnik_totient_bound hg q a hq ha
  exact ⟨p, hp, hc, hu⟩

theorem proved_grh_linnik (hg : PrimitiveGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ q a : ℕ, 1 ≤ q → a.Coprime q →
      ∃ p : ℕ, p.Prime ∧ p % q = a % q ∧
        (p : ℝ) ≤ C * (q : ℝ)^2 * Real.log (3 * (q : ℝ))^4 := by
  refine ⟨4 * 10^50, by norm_num, ?_⟩
  intro q a hq ha
  obtain ⟨p, hp, hc, _, hu⟩ := proved_grh_linnik_totient_bound hg q a hq ha
  refine ⟨p, hp, hc, hu.trans ?_⟩
  gcongr
  exact Nat.totient_le _

end
end GRHApplications
