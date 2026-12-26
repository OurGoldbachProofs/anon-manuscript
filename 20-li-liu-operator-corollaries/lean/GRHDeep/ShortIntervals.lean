module

public import GRHDeep.PrimeGaps

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeep
noncomputable section
open GRHPillars MeasureTheory Set Filter
open scoped Classical

open Real

/-- Consecutive primes straddling any real cutoff from 2 onward. -/
lemma consecutive (X : ℝ) (hx : 2 ≤ X) :
    ∃ n : ℕ, (Nat.nth Nat.Prime n : ℝ) ≤ X ∧ X < Nat.nth Nat.Prime (n+1) := by
  have h : ∃ n, X < (Nat.nth Nat.Prime n : ℝ) := by
    obtain ⟨n,hn⟩ := exists_nat_gt X
    exact ⟨n,hn.trans_le (Nat.cast_le.mpr
      ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le n))⟩
  have hh := Nat.find_spec h
  cases he : Nat.find h with
  | zero => rw [he,Nat.nth_prime_zero_eq_two,Nat.cast_ofNat] at hh; linarith
  | succ n =>
    refine ⟨n,le_of_not_gt (Nat.find_min h (by omega)),?_⟩
    rwa [he] at hh

/-- A real starting point and a one-logarithm length. -/
theorem prime_short_interval_log (hg : PrimitiveGRH) (X : ℝ) (hx : 2 ≤ X) :
    ∃ p : ℕ, p.Prime ∧ X < p ∧
      (p:ℝ) ≤ X + 10^23 * √X * log (3*X) := by
  obtain ⟨n,hl,hu⟩ := consecutive X hx
  refine ⟨_,nth_prime (n+1),hu,?_⟩
  have hp : (2:ℝ) ≤ Nat.nth Nat.Prime n := by exact_mod_cast (nth_prime n).two_le
  have hd := prime_gap hg n
  rw [primeGap_cast] at hd
  refine le_trans (by linarith only [hd] : (Nat.nth Nat.Prime (n+1):ℝ) ≤
    Nat.nth Nat.Prime n + 10^23 * √(Nat.nth Nat.Prime n:ℝ) * log (3*(Nat.nth Nat.Prime n:ℝ))) ?_
  have := log_nonneg (by linarith : 1 ≤ 3*(Nat.nth Nat.Prime n:ℝ))
  gcongr

/-- An even Goldbach number with one summand fixed to 3. -/
theorem binary_goldbach_short_interval_log (hg : PrimitiveGRH) (X : ℝ) (hx : 1 ≤ X) :
    ∃ N : ℕ, X < N ∧ (N:ℝ) ≤ X + (10^23+3) * √X * log (3*X) ∧ Even N ∧
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + q := by
  have hl : 1 ≤ log (3*X) :=
    (le_log_iff_exp_le (by linarith)).mpr (by linarith [exp_one_lt_three])
  have hb := one_le_mul_of_one_le_of_one_le (one_le_sqrt.mpr hx) hl
  rcases le_or_gt 2 X with h|h
  · obtain ⟨p,hp,hy,hu⟩ := prime_short_interval_log hg X h
    have ho : Odd p := hp.odd_of_ne_two (by rintro rfl; push_cast at hy; linarith)
    refine ⟨p+3, ?_, ?_, ho.add_odd (by decide), p, 3, hp, Nat.prime_three, rfl⟩
    · push_cast; linarith
    · push_cast; linarith only [hu,hb]
  · refine ⟨6,?_,?_,by decide,3,3,Nat.prime_three,Nat.prime_three,rfl⟩ <;>
      push_cast <;> linarith

end
end GRHDeep
