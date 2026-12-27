module
public import QuarticAndSexticTwistsMordell.QstCubicTorsion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

lemma cubic_ord_dvd (a : ℤ) (p : ℕ) : (p : ℤ) ^ a.natAbs.factorization p ∣ a := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast]
  exact Nat.ordProj_dvd _ _

lemma cubic_unit_decomp (a : ℤ) (p : ℕ) :
    locUnit a p * (p : ℤ) ^ a.natAbs.factorization p = a :=
  Int.ediv_mul_cancel (cubic_ord_dvd a p)

lemma cubic_unit_primitive {a : ℤ} (ha : a ≠ 0) {p : ℕ} (hp : p.Prime) :
    ¬ (p : ℤ) ∣ locUnit a p := by
  rw [← Int.natAbs_dvd_natAbs, locUnit, Int.natAbs_ediv_of_dvd (cubic_ord_dvd a p),
    Int.natAbs_pow, Int.natAbs_natCast]
  exact Nat.not_dvd_ordCompl hp (Int.natAbs_ne_zero.mpr ha)

lemma cubic_unit_eq {n : ℕ} (hn : n ≠ 0) {k d : ℤ}
    (he : k * d ^ 6 = -432 * (n : ℤ) ^ 2) {p : ℕ} (hp : p.Prime) :
    locUnit k p * locUnit d p ^ 6 = locUnit (-432) p * locUnit n p ^ 2 := by
  have hh := cubic_scale_val hn he p
  have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  apply mul_right_cancel₀ (pow_ne_zero (k.natAbs.factorization p + 6 * d.natAbs.factorization p) hp')
  calc
    _ = (locUnit k p * p ^ k.natAbs.factorization p) *
        (locUnit d p * p ^ d.natAbs.factorization p) ^ 6 := by rw [pow_add, mul_comm 6, pow_mul]; ring
    _ = -432 * (n : ℤ) ^ 2 := by rw [cubic_unit_decomp, cubic_unit_decomp, he]
    _ = (locUnit (-432) p * p ^ (-432 : ℤ).natAbs.factorization p) *
        (locUnit n p * p ^ (n : ℤ).natAbs.factorization p) ^ 2 := by
          rw [cubic_unit_decomp, cubic_unit_decomp]
    _ = _ := by
      rw [hh, pow_add, mul_comm 2, pow_mul, Int.natAbs_natCast,
        show (-432 : ℤ).natAbs = 432 by rfl]
      ring

lemma cubic_mod_pow (a m : ℤ) (e : ℕ) : a ^ e % m = (a % m) ^ e % m := by
  exact Int.ModEq.pow e (show a ≡ a % m [ZMOD m] by rw [Int.ModEq, Int.emod_emod])

lemma cubic_mod4 {a : ℤ} (ha : ¬2 ∣ a) : a ^ 2 % 4 = 1 ∧ a ^ 6 % 4 = 1 := by
  rw [cubic_mod_pow a 4 2, cubic_mod_pow a 4 6]
  have hh : a % 4 = 1 ∨ a % 4 = 3 := by omega
  rcases hh with h | h <;> rw [h] <;> decide

lemma cubic_mod9 {a : ℤ} (ha : ¬3 ∣ a) : a ^ 6 % 9 = 1 ∧ a ^ 2 % 3 = 1 := by
  rw [cubic_mod_pow a 9 6, cubic_mod_pow a 3 2]
  have hh : a % 9 = 1 ∨ a % 9 = 2 ∨ a % 9 = 4 ∨ a % 9 = 5 ∨ a % 9 = 7 ∨ a % 9 = 8 := by omega
  have hh' : a % 3 = 1 ∨ a % 3 = 2 := by omega
  constructor
  · rcases hh with h | h | h | h | h | h <;> rw [h] <;> decide
  · rcases hh' with h | h <;> rw [h] <;> decide

lemma cubic_unit2 {n : ℕ} (hn : n ≠ 0) {k d : ℤ}
    (he : k * d ^ 6 = -432 * (n : ℤ) ^ 2) : locUnit k 2 % 4 = 1 := by
  have hd := (cubic_scale_nonzero hn he).2
  have hd' := (cubic_mod4 (a := locUnit d 2)
    (by exact_mod_cast cubic_unit_primitive hd Nat.prime_two)).2
  have hn' := (cubic_mod4 (a := locUnit n 2)
    (by exact_mod_cast cubic_unit_primitive (show (n : ℤ) ≠ 0 by exact_mod_cast hn) Nat.prime_two)).1
  have h := congrArg (fun a : ℤ => a % 4) (cubic_unit_eq hn he Nat.prime_two)
  change _ * _ % 4 = _ * _ % 4 at h
  rw [Int.mul_emod, hd', Int.mul_emod (locUnit (-432) 2), hn',
    show locUnit (-432) 2 = -27 by decide +kernel] at h
  simpa using h

lemma cubic_unit3 {n : ℕ} (hn : n ≠ 0) {k d : ℤ}
    (he : k * d ^ 6 = -432 * (n : ℤ) ^ 2) :
    locUnit k 3 % 9 = (-16 * (locUnit n 3 % 9) ^ 2) % 9 ∧ locUnit k 3 % 3 = 2 := by
  have hd := (cubic_scale_nonzero hn he).2
  have hd' := (cubic_mod9 (a := locUnit d 3)
    (by exact_mod_cast cubic_unit_primitive hd Nat.prime_three)).1
  have hn' := (cubic_mod9 (a := locUnit n 3)
    (by exact_mod_cast cubic_unit_primitive (show (n : ℤ) ≠ 0 by exact_mod_cast hn) Nat.prime_three)).2
  have h := cubic_unit_eq hn he Nat.prime_three
  rw [show locUnit (-432) 3 = -16 by decide +kernel] at h
  constructor
  · have h' := congrArg (fun a : ℤ => a % 9) h
    change _ * _ % 9 = _ * _ % 9 at h'
    rw [Int.mul_emod, hd', mul_one, Int.emod_emod, Int.mul_emod, cubic_mod_pow _ 9 2,
      ← Int.mul_emod] at h'
    exact h'
  · have h' := congrArg (fun a : ℤ => a % 3) h
    change _ * _ % 3 = _ * _ % 3 at h'
    have hd'' : locUnit d 3 ^ 6 % 3 = 1 := by omega
    rw [Int.mul_emod, hd'', mul_one, Int.emod_emod, Int.mul_emod, hn'] at h'
    exact h'

lemma cubic_sign_two {n : ℕ} (hn : PowerFree 3 n) {k d : ℤ}
    (he : k * d ^ 6 = -432 * (n : ℤ) ^ 2) (hk : PowerFree 6 k) :
    sexticTwo (k.natAbs.factorization 2) (locUnit k 2) = if 2 ∣ n then -1 else 1 := by
  have hn' : n ≠ 0 := by exact_mod_cast hn.1
  have hv := cubic_scale_val hn' he 2
  rw [show Nat.factorization 432 2 = 4 by decide +kernel] at hv
  have hl := cubic_exponent_lt hk Nat.prime_two
  have hm := cubic_n_lt hn Nat.prime_two
  rw [sexticTwo, Int.emod_emod_of_dvd _ (by decide : (4 : ℤ) ∣ 16),
    cubic_unit2 hn' he, Nat.mod_eq_of_lt hl]
  simp only [Nat.prime_two.dvd_iff_one_le_factorization hn']
  split
  · have h : k.natAbs.factorization 2 = 0 ∨ k.natAbs.factorization 2 = 2 := by omega
    rcases h with h | h <;> rw [h] <;> decide
  · rw [show k.natAbs.factorization 2 = 4 by omega]
    decide


def cubicNine (n : ℕ) : ℤ :=
  let r := n % 9
  signBit (r == 0 || r == 2 || r == 4 || r == 5 || r == 7)

lemma cubic_sign_three {n : ℕ} (hn : PowerFree 3 n) {k d : ℤ}
    (he : k * d ^ 6 = -432 * (n : ℤ) ^ 2) (hk : PowerFree 6 k) :
    sexticThree (k.natAbs.factorization 3) (locUnit k 3) = -cubicNine n := by
  have hn' : n ≠ 0 := by exact_mod_cast hn.1
  have hv := cubic_scale_val hn' he 3
  rw [show Nat.factorization 432 3 = 3 by decide +kernel] at hv
  have hl := cubic_exponent_lt hk Nat.prime_three
  have hm := cubic_n_lt hn Nat.prime_three
  have h3 := Nat.prime_three.dvd_iff_one_le_factorization hn'
  have h9 : 9 ∣ n ↔ 2 ≤ n.factorization 3 :=
    Nat.prime_three.pow_dvd_iff_le_factorization (k := 2) hn'
  obtain ⟨hu, hu'⟩ := cubic_unit3 hn' he
  rw [sexticThree, Int.emod_emod_of_dvd _ (by decide : (9 : ℤ) ∣ 27), Nat.mod_eq_of_lt hl,
    cubicNine]
  have hm' : n.factorization 3 = 0 ∨ n.factorization 3 = 1 ∨ n.factorization 3 = 2 := by omega
  rcases hm' with h | h | h
  · have hu₀ : locUnit n 3 = (n : ℤ) := by simp only [locUnit, Int.natAbs_natCast, h,
      pow_zero, Int.ediv_one]
    rw [hu₀, ← show ((n % 9 : ℕ) : ℤ) = (n : ℤ) % 9 by exact_mod_cast Int.natCast_emod n 9] at hu
    rw [show k.natAbs.factorization 3 = 3 by omega, hu]
    have : n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 4 ∨ n % 9 = 5 ∨ n % 9 = 7 ∨ n % 9 = 8 := by omega
    rcases this with h | h | h | h | h | h <;> rw [h] <;> decide
  · rw [show k.natAbs.factorization 3 = 5 by omega]
    change signBit ((locUnit k 3 % 9) % 3 == 2) = _
    rw [Int.emod_emod_of_dvd _ (by decide : (3 : ℤ) ∣ 9), hu']
    have : n % 9 = 3 ∨ n % 9 = 6 := by omega
    rcases this with h | h <;> rw [h] <;> decide
  · rw [show k.natAbs.factorization 3 = 1 by omega]
    change signBit ((locUnit k 3 % 9) % 3 == 1) = _
    rw [Int.emod_emod_of_dvd _ (by decide : (3 : ℤ) ∣ 9), hu', show n % 9 = 0 by omega]
    decide

end QuarticAndSexticTwistsMordell

