module

public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmSpecial

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

theorem tower_cast (n : ℕ) : (tow 6 n : ℝ) = (2:ℝ)^(tow 5 n) := by
  rw [show tow 6 n = 2 ^ tow 5 n by rfl, Nat.cast_pow, Nat.cast_ofNat]

theorem max_third (h : TheoremA) (m : ℕ) (hm : 10^15 * 4 = m) :
    EffectiveAbcMax ((2:ℝ)^(tow 5 m)) (1/3) := by
  have a := h (1/3) (by norm_num)
  have e : ⌈(1:ℝ)/(1/3)⌉₊ = 3 := by norm_num
  have hm' : 10^15 * (1 + ⌈(1:ℝ)/(1/3)⌉₊) = m := by rw [e]; exact hm
  rw [hm', tower_cast] at a
  exact a

theorem finite_obstruction {k : ℕ} (h : TheoremA) (hk : 138 ≤ k)
    (bad : ¬ Good 3 2 k) (m : ℕ) (hm : 10^15 * 4 = m) : k < tow 5 m := by
  have lt := third_obstruction (max_third h m hm) hk bad
  exact lt_of_not_ge (fun hle => lt.not_ge (pow_le_pow_right₀ (by norm_num) hle))

theorem tower_dominates (j n : ℕ) : n ≤ tow j n := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact ih.trans (Nat.lt_two_pow_self.le)

theorem remaining_interval : 471600001 < tow 5 (10^15 * 4) := by
  exact lt_of_lt_of_le (by decide : 471600001 < 10^15 * 4) (tower_dominates 5 _)

end Iwm
