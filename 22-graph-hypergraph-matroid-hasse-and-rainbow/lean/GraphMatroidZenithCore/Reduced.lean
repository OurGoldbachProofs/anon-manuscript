import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace GraphMatroidZenith

variable {p k m n : ℕ} {A D : ℤ}

/-- Legendre's formula on the first two base-p digits. -/
theorem shortFactorial (hp : p.Prime) (hk : k < p) (hm : m < p) :
    (k * p + m).factorial.factorization p = k := by
  have ht : k * p + m < p ^ 2 := by
    have h := Nat.mul_le_mul_right p (show k + 1 ≤ p from hk)
    nlinarith
  by_cases he : k * p + m = 0
  · have hk0 : k = 0 := by
      have h : k * p = 0 := by omega
      exact (Nat.mul_eq_zero.mp h).resolve_right hp.ne_zero
    rw [he, hk0]
    simp
  rw [Nat.factorization_factorial hp (Nat.log_lt_of_lt_pow he ht),
    show Finset.Ico 1 2 = ({1} : Finset ℕ) by decide, Finset.sum_singleton, pow_one,
    add_comm, Nat.add_mul_div_right _ _ hp.pos, Nat.div_eq_of_lt hm, zero_add]

/-- Exact transfer of all digits under the signed normalization, including zero counts. -/
theorem reducedDigits (hp : p.Prime) (hk : k < p) (hm : 0 < m) (hmp : m < p)
    (hn : n = k * p + m)
    (hs : (n.factorial : ℤ) * ((n - 1).factorial : ℤ) * D = (-1 : ℤ) ^ n.choose 2 * A)
    (r : ℕ) : ((p : ℤ) ^ (2 * k + r) ∣ A) ↔ ((p : ℤ) ^ r ∣ D) := by
  have hab := congrArg Int.natAbs hs
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_neg,
    Int.natAbs_one, one_pow, one_mul] at hab
  rw [← Int.natAbs_dvd_natAbs, ← Int.natAbs_dvd_natAbs (a := (p : ℤ)^r),
    Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast, ← hab]
  by_cases hd : D.natAbs = 0
  · simp [hd]
  have hz := Nat.factorial_ne_zero n
  have ht := Nat.factorial_ne_zero (n - 1)
  have hf : n.factorial.factorization p = k := by rw [hn, shortFactorial hp hk hmp]
  have hg : (n - 1).factorial.factorization p = k := by
    rw [show n - 1 = k * p + (m - 1) by omega, shortFactorial hp hk (by omega)]
  rw [hp.pow_dvd_iff_le_factorization (mul_ne_zero (mul_ne_zero hz ht) hd),
    hp.pow_dvd_iff_le_factorization hd, Nat.factorization_mul (mul_ne_zero hz ht) hd,
    Nat.factorization_mul hz ht, Finsupp.add_apply, Finsupp.add_apply, hf, hg]
  omega

theorem reducedDivide (h : (p : ℤ) ^ (3 * k + 1) ∣ A) (hp : p.Prime) (hk : k < p)
    (hm : 0 < m) (hmp : m < p) (hn : n = k * p + m)
    (hs : (n.factorial : ℤ) * ((n - 1).factorial : ℤ) * D = (-1 : ℤ) ^ n.choose 2 * A) :
    (p : ℤ) ^ (k + 1) ∣ D := by
  apply (reducedDigits hp hk hm hmp hn hs _).mp
  rwa [show 2 * k + (k + 1) = 3 * k + 1 by omega]

end GraphMatroidZenith
