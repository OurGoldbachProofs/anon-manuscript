module

public import SingmasterPascalAndErdosMoserSystems.SpmEmLift
public import SingmasterPascalAndErdosMoserSystems.SpmEmMinus

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm.Em

/-- At a prime of the base, the full FLT period cannot divide the exponent.
The descent works for every integral scaling of the right hand side. -/
theorem no_period {p k : ℕ} (hp : Nat.Prime p) (hk : 0 < k) (he : Even k)
    (hper : p - 1 ∣ k) (m : ℕ) (hm : 0 < m) (hd : p ∣ m) : ¬ m ∣ powers m k := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro heq
    have h0 : (powers m k : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ p).mpr (hd.trans heq)
    rw [prime_blocks hp hd hk, ite_eq_left hper, mul_neg, mul_one, neg_eq_zero,
      ZMod.natCast_eq_zero_iff] at h0
    have hmp : m / p * p = m := Nat.div_mul_cancel hd
    have hn := Nat.div_pos (Nat.le_of_dvd hm hd) hp.pos
    apply ih (m / p) (Nat.div_lt_self hm hp.one_lt) hn h0
    have hz := lift_period h0 hk he
    have hdiv : m / p * p ∣ powers (m / p * p) k := by rwa [hmp]
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hdiv, eq_comm, ← Nat.cast_mul,
      ZMod.natCast_eq_zero_iff, mul_comm (m / p), Nat.mul_dvd_mul_iff_left hp.pos] at hz
    exact hz

theorem Scaled.avoid {a m p k : ℕ} (h : Scaled a m k) (he : Even k)
    (hp : Nat.Prime p) (hd : p ∣ m) : ¬ p - 1 ∣ k := by
  intro hh
  apply no_period hp h.2.1 he hh m h.1 hd
  rw [h.2.2]
  exact dvd_mul_of_dvd_right (dvd_pow_self _ h.2.1.ne') _

theorem Scaled.odd_base {a m k : ℕ} (h : Scaled a m k) (he : Even k) : Odd m := by
  have hn : ¬ 2 ∣ m := fun hd => h.avoid he Nat.prime_two hd (one_dvd k)
  rw [Nat.odd_iff]
  omega

theorem Scaled.not_three {a m k : ℕ} (h : Scaled a m k) (he : Even k) : ¬ 3 ∣ m :=
  fun hd => h.avoid he Nat.prime_three hd (even_iff_two_dvd.mp he)

theorem Solution.odd_base {m k : ℕ} (h : Solution m k) : Odd m := by
  rcases le_or_gt m 3 with hm | hm
  · rw [((small_iff hm).mp h).1]
    decide
  exact h.scaled.odd_base (h.even hm)

theorem Solution.avoid {m p k : ℕ} (h : Solution m k) (hm : 3 < m)
    (hp : Nat.Prime p) (hd : p ∣ m) : ¬ p - 1 ∣ k :=
  h.scaled.avoid (h.even hm) hp hd

theorem Solution.not_three {m k : ℕ} (h : Solution m k) (hm : 3 < m) : ¬ 3 ∣ m :=
  h.scaled.not_three (h.even hm)

end Spm.Em
