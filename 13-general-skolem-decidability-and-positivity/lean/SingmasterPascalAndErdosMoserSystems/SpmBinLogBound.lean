module

public import SingmasterPascalAndErdosMoserSystems.SpmBinWindow

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm

/-- With b + 3a ≤ log₂ L, all short displacements cost at most L / 2^a.
Only the prefix of length L / b contributes a leading term. -/
theorem N_budget {t a b : ℕ} (ht : 1 < t) (hb : 0 < b)
    (h : b + 3 * a ≤ Nat.log 2 (Nat.log 2 t)) :
    N t ≤ 2 * (Nat.log 2 t / b) + 6 * (Nat.log 2 t / 2 ^ a) + 2 := by
  have hl : 0 < Nat.log 2 t := (Nat.le_log_iff_pow_le (by decide : 1 < 2)
    (show t ≠ 0 by omega)).mpr (by simp; omega)
  have p := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hl.ne').mp h
  rw [show b + 3 * a = b + a + a + a by omega, pow_add, pow_add, pow_add] at p
  have q := (Nat.le_div_iff_mul_le (Nat.two_pow_pos a)).mpr p
  have := N_window ht hb (Nat.two_pow_pos a)
  omega

theorem scale_budget {L J b v X : ℕ} (hl : 2 * J ≤ L)
    (hb : J ≤ 4 * b) (hs : 4 * J ≤ 9 * v)
    (h : X ≤ 2 * (L / b) + 6 * (L / v) + 2) : J * X ≤ 23 * L := by
  have b1 := Nat.mul_le_mul_right (L / b) hb
  have s1 := Nat.mul_le_mul_right (L / v) hs
  have h1 := Nat.mul_le_mul_left J h
  linarith only [hl, b1, s1, h1, Nat.mul_div_le L b, Nat.mul_div_le L v, Nat.zero_le L]

theorem three_scale {a : ℕ} (ha : 3 ≤ a) : 24 * a ≤ 9 * 2 ^ a := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ i hi ih => rw [pow_succ]; omega

theorem log_cost {L : ℕ} (h : 1 ≤ Nat.log 2 L) : 2 * Nat.log 2 L ≤ L := by
  have hL : L ≠ 0 := by intro e; simp [e] at h
  refine le_trans ?_ (Nat.pow_log_le_self 2 hL)
  generalize Nat.log 2 L = j at h ⊢
  induction j, h using Nat.le_induction with
  | base => decide
  | succ i hi ih => rw [pow_succ]; omega

/-- Explicit elementary multiplicity estimate with base-two floors.
For J ≥ 12 take a = floor(J/6) + 1 and b = J - 3a. -/
theorem N_log_log {t : ℕ} (ht : 1 < t) :
    Nat.log 2 (Nat.log 2 t) * N t ≤ 23 * Nat.log 2 t := by
  let J := Nat.log 2 (Nat.log 2 t)
  by_cases hj : J < 12
  · have h := (N_le_twice_left ht).trans (Nat.mul_le_mul_left 2 (left_card_log ht))
    apply le_trans (Nat.mul_le_mul (show J ≤ 11 by omega) h)
    omega
  · let a := J / 6 + 1
    let b := J - 3 * a
    have ha : 3 ≤ a := by unfold a; omega
    have hb : J ≤ 4 * b := by unfold b a; omega
    have hs : 4 * J ≤ 9 * 2 ^ a := le_trans (by unfold a; omega) (three_scale ha)
    have h := N_budget ht (show 0 < b by omega) (show b + 3 * a ≤ J by unfold b a; omega)
    exact scale_budget (log_cost (show 1 ≤ J by omega)) hb hs h

end Spm
