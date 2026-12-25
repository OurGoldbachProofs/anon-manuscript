import Mathlib

namespace TwistCompatibility.Elliptic
set_option maxHeartbeats 2000000

theorem prime_factors :
    Nat.Prime 2 ∧ Nat.Prime 3 ∧ Nat.Prime 5 ∧ Nat.Prime 7 ∧ Nat.Prime 11 ∧
    Nat.Prime 13 ∧ Nat.Prime 19 ∧ Nat.Prime 31 ∧ Nat.Prime 17 ∧ Nat.Prime 41 ∧
    Nat.Prime 89 ∧ Nat.Prime 137 ∧ Nat.Prime 257 ∧ Nat.Prime 313 ∧ Nat.Prime 937 ∧
    Nat.Prime 2297 ∧ Nat.Prime 1091137 ∧ Nat.Prime 17458183 := by norm_num

/-- The supplementary laws and reciprocity are used with *positive* primes. -/
theorem reciprocity {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : p ≠ 2)
    (hq : q ≠ 2) (hne : p ≠ q) :
    legendreSym q p * legendreSym p q = (-1) ^ (p / 2 * (q / 2)) :=
  legendreSym.quadratic_reciprocity hp hq hne

theorem signed_pair {p q r : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    (hp : p % 8 = 1) (hq : q ≠ 2) (hr : r ≠ 2)
    (s : ℤ) (hs : s = 1 ∨ s = -1) :
    legendreSym p (s * q * r) = legendreSym q p * legendreSym r p := by
  have h : p % 4 = 1 := by omega
  have a : legendreSym p s = 1 := by
    rcases hs with rfl|rfl
    · exact legendreSym.at_one p
    · rw [legendreSym.eq_one_iff p (by simp), Int.cast_neg, Int.cast_one, ZMod.exists_sq_eq_neg_one_iff]
      omega
  rw [legendreSym.mul, legendreSym.mul, a, one_mul,
    legendreSym.quadratic_reciprocity_one_mod_four h hq,
    legendreSym.quadratic_reciprocity_one_mod_four h hr]

theorem jacobi_values :
    jacobiSym 17 89 = 1 ∧ jacobiSym 17 257 = 1 ∧ jacobiSym 17 2297 = 1 ∧
    jacobiSym 89 257 = 1 ∧ jacobiSym 89 2297 = 1 ∧ jacobiSym 257 2297 = 1 ∧
    jacobiSym 313 17 = -1 ∧ jacobiSym 313 89 = -1 ∧
    jacobiSym 313 257 = -1 ∧ jacobiSym 313 2297 = -1 ∧
    jacobiSym 17 137 = 1 ∧ jacobiSym 17 937 = 1 ∧ jacobiSym 137 937 = 1 ∧
    jacobiSym 41 17 = -1 ∧ jacobiSym 41 137 = -1 ∧ jacobiSym 41 937 = -1 ∧
    jacobiSym 17 1091137 = 1 ∧ jacobiSym 137 1091137 = 1 ∧ jacobiSym 937 1091137 = 1 ∧
    jacobiSym 17 17458183 = 1 ∧ jacobiSym 137 17458183 = 1 ∧ jacobiSym 937 17458183 = 1 := by
  norm_num

end TwistCompatibility.Elliptic
