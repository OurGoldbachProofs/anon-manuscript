module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseWallPolynomial
public import Mathlib.NumberTheory.LSeries.PrimesInAP

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Ese.Wall

variable {q r k : ℕ}

/-- A primitive square class contains squares of arbitrarily large primes. -/
theorem prime_root (hq : 0 < q) (hr : r.Coprime q) (hs : ∃ a : ℕ, a ^ 2 ≡ r [MOD q])
    (B : ℕ) : ∃ u > B, u.Prime ∧ u ^ 2 ≡ r [MOD q] := by
  obtain ⟨a, ha⟩ := hs
  have hc : (a ^ 2).Coprime q := ha.gcd_eq.trans hr.gcd_eq_one
  have hc' := (Nat.coprime_pow_left_iff (by decide : 0 < 2) a q).mp hc
  obtain ⟨u, hu, hp, hm⟩ := Nat.forall_exists_prime_gt_and_modEq B hq.ne' hc'
  exact ⟨u, hu, hp, (hm.pow 2).trans ha⟩

/-- Inside any primitive square class there is a primitive subclass on which
an arbitrary given finite list misses every sufficiently large argument. -/
theorem missed_subclass (hk : 0 < k) (hq : 0 < q) (hr : r.Coprime q)
    (hs : ∃ a : ℕ, a ^ 2 ≡ r [MOD q])
    (L : List (Polynomial ℚ × Polynomial ℚ × Polynomial ℚ)) :
    ∃ M u b : ℕ, 0 < M ∧ q ∣ M ∧ u.Prime ∧ (u ^ 2).Coprime M ∧
      u ^ 2 ≡ r [MOD q] ∧ ∀ n > b, n ≡ u ^ 2 [MOD M] →
      ∀ P Q R : Polynomial ℚ, (P, Q, R) ∈ L → ¬Valid k n P Q R := by
  obtain ⟨d, b, hd, h⟩ := finite_progressions hk L
  obtain ⟨u, hu, hp, hm⟩ := prime_root hq hr hs (max b (q * d))
  have hc : u.Coprime (q * d) := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Nat.mul_pos hq hd) (by omega))
  refine ⟨q * d, u, b, Nat.mul_pos hq hd, dvd_mul_right _ _, hp, hc.pow_left 2, hm, ?_⟩
  intro n hn hnm
  exact h hp hn (by omega) (hnm.of_mul_left q)

/-- No finite family of rational polynomials covers even the primes in
a primitive square class. There is no degree bound and no assumed integrality
or positivity away from the arguments where a formula is used. -/
theorem missed_primes (hk : 0 < k) (hq : 0 < q) (hr : r.Coprime q)
    (hs : ∃ a : ℕ, a ^ 2 ≡ r [MOD q])
    (L : List (Polynomial ℚ × Polynomial ℚ × Polynomial ℚ)) (B : ℕ) :
    ∃ p > B, p.Prime ∧ p ≡ r [MOD q] ∧
      ∀ P Q R : Polynomial ℚ, (P, Q, R) ∈ L → ¬Valid k p P Q R := by
  obtain ⟨M, u, b, hM, hd, _, hc, hm, h⟩ := missed_subclass hk hq hr hs L
  obtain ⟨p, hp, hp', hp''⟩ := Nat.forall_exists_prime_gt_and_modEq (max b B) hM.ne' hc
  exact ⟨p, by omega, hp', (hp''.of_dvd hd).trans hm, h p (by omega) hp''⟩

/-- In particular, an individual progression formula cannot work at all large primes. -/
theorem missed_prime (hk : 0 < k) (hq : 0 < q) (hr : r.Coprime q)
    (hs : ∃ a : ℕ, a ^ 2 ≡ r [MOD q]) (P Q R : Polynomial ℚ) (B : ℕ) :
    ∃ p > B, p.Prime ∧ p ≡ r [MOD q] ∧ ¬Valid k p P Q R := by
  obtain ⟨p, hp, hp', hm, hn⟩ := missed_primes hk hq hr hs [(P, Q, R)] B
  exact ⟨p, hp, hp', hm, hn P Q R (List.mem_cons_self ..)⟩

end Ese.Wall
