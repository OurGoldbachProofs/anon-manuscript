module

public import SingmasterPascalAndErdosMoserSystems.SpmBinRows

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm

/-- A two-point bracket excludes the entire column from a fibre. -/
theorem no_row_in_gap {n m k t : ℕ} (lo : m.choose k < t)
    (hi : t < (m + 1).choose k) : n.choose k ≠ t := by
  rcases le_or_gt n m with h | h
  · exact (lt_of_le_of_lt (Nat.choose_le_choose k h) lo).ne
  · exact (lt_of_lt_of_le hi (Nat.choose_le_choose k h)).ne'

theorem record_triangle : Nat.choose 78 2 = 3003 := by
  rw [Nat.choose_two_right]

theorem record_cubic {n : ℕ} : n.choose 3 ≠ 3003 := by
  apply no_row_in_gap (m := 27) <;>
    norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]

theorem record_quartic {n : ℕ} : n.choose 4 ≠ 3003 := by
  apply no_row_in_gap (m := 17) <;>
    norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]

theorem record_quintic : Nat.choose 15 5 = 3003 := by
  norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]

theorem record_sextic : Nat.choose 14 6 = 3003 := by
  norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]

theorem record_cutoff {n k : ℕ} (hl : 2 * k ≤ n) (he : n.choose k = 3003) : k < 7 := by
  by_contra! hk
  have hc : 3003 < Nat.centralBinom 7 := by
    norm_num [Nat.centralBinom_eq_two_mul_choose,
      Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]
  have hb := Nat.centralBinom_strictMono.monotone hk
  rw [Nat.centralBinom_eq_two_mul_choose] at hb
  exact (lt_of_lt_of_le hc (hb.trans (Nat.choose_le_choose k hl))).ne he.symm

end Spm
