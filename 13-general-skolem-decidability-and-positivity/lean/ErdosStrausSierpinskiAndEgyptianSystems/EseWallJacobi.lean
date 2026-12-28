module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Ese.Wall

/-- Reciprocity at a modulus congruent to minus one modulo four times an odd factor. -/
theorem odd_factor {a m : ℕ} (ha : Odd a) (h : 4 * a ∣ m + 1) :
    jacobiSym a m = 1 := by
  have hd : a ∣ m + 1 := dvd_trans (dvd_mul_left _ _) h
  have h4 : m % 4 = 3 := by
    have := Nat.mod_eq_zero_of_dvd (dvd_trans (dvd_mul_right 4 a) h)
    omega
  have hm : Odd m := Nat.odd_iff.mpr (by omega)
  have hc : jacobiSym m a = jacobiSym (-1) a := by
    apply jacobiSym.mod_left'
    have h' : (a : ℤ) ∣ (m : ℤ) + 1 := by exact_mod_cast hd
    change (m : ℤ) ≡ -1 [ZMOD a]
    exact Int.ModEq.symm (Int.modEq_iff_dvd.mpr (by simpa using h'))
  rw [jacobiSym.at_neg_one ha] at hc
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp ha) with h1 | h3
  · rw [jacobiSym.quadratic_reciprocity_one_mod_four h1 hm, hc,
        ZMod.χ₄_nat_one_mod_four h1]
  · rw [jacobiSym.quadratic_reciprocity_three_mod_four h3 h4, hc,
        ZMod.χ₄_nat_three_mod_four h3, neg_neg]

/-- Even factors contribute a power of the supplementary character at seven modulo eight. -/
theorem factor {a m : ℕ} (ha : 0 < a) (h : 4 * a ∣ m + 1) :
    jacobiSym a m = 1 := by
  obtain ⟨e, b, hb, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd ha.ne' 2 (by decide)
  have hb' : Odd b := Nat.odd_iff.mpr (by omega)
  have hd : 4 * b ∣ m + 1 := dvd_trans (Nat.mul_dvd_mul_left _ (dvd_mul_left _ _)) h
  rw [Nat.cast_mul, jacobiSym.mul_left, odd_factor hb' hd, mul_one, Nat.cast_pow,
    jacobiSym.pow_left, Nat.cast_ofNat]
  cases e with
  | zero => exact pow_zero _
  | succ e =>
    have hm8 : m % 8 = 7 := by
      have h8 : 8 ∣ m + 1 := dvd_trans ⟨2 ^ e * b, by ring⟩ h
      have := Nat.mod_eq_zero_of_dvd h8
      omega
    have hm : Odd m := Nat.odd_iff.mpr (by omega)
    rw [jacobiSym.at_two hm, ZMod.χ₈_nat_eq_if_mod_eight, Nat.odd_iff.mp hm, hm8]
    simp

/-- The residue of a negative square times the factor cannot be a square. -/
theorem obstruction {b c d m t e : ℕ} (hb : 0 < b) (hd : 0 < d)
    (hm : m + 1 = 4 * b * c * d) (he : t ^ 2 + 4 * b ^ 2 * d = m * e) :
    False := by
  have h4 : m % 4 = 3 := by
    rw [show 4 * b * c * d = 4 * (b * c * d) by ring] at hm
    omega
  have ho : Odd m := Nat.odd_iff.mpr (by omega)
  have hb' : 4 * b ∣ m + 1 := ⟨c*d, by rw [hm]; ring⟩
  have hd' : 4 * d ∣ m + 1 := ⟨b*c, by rw [hm]; ring⟩
  have he' : (t : ℤ) ^ 2 + 4 * (b : ℤ) ^ 2 * (d : ℤ) = (m : ℤ) * (e : ℤ) := by
    exact_mod_cast he
  have hx : jacobiSym ((t : ℤ) ^ 2) m = jacobiSym (-(4 * (b : ℤ) ^ 2 * (d : ℤ))) m := by
    apply jacobiSym.mod_left'
    change (t : ℤ) ^ 2 ≡ -(4 * (b : ℤ) ^ 2 * (d : ℤ)) [ZMOD m]
    exact Int.ModEq.symm (Int.modEq_iff_dvd.mpr ⟨e, by simpa using he'⟩)
  rw [jacobiSym.neg _ ho, ZMod.χ₄_nat_three_mod_four h4, jacobiSym.mul_left,
      jacobiSym.mul_left, jacobiSym.pow_left, factor hd hd', jacobiSym.pow_left,
      factor hb hb', jacobiSym.at_four ho] at hx
  nlinarith only [sq_nonneg (jacobiSym t m), hx]

end Ese.Wall
