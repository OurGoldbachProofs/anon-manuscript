import LogRankSignedRectangleAndTensorSystems.LrsBase

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

theorem twice_le_two_pow (k : ℕ) : 2 * k ≤ 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    cases k with
    | zero => decide
    | succ k => omega

-- Explicit inversion including the singleton and zero rank cases.
theorem subset_entropy_bound {m r : ℕ} (h : 2 ^ m ≤ (m + 1) ^ r) :
    m ≤ (2 * Nat.clog 2 r + 2) * r := by
  by_cases hr : r = 0
  · subst r
    simp only [pow_zero, mul_zero] at h ⊢
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by simpa using h : 2 ^ m ≤ 2 ^ 0)
  let q := m / r
  let l := Nat.clog 2 r
  have hr' : 0 < r := Nat.pos_of_ne_zero hr
  have hq : 2 ^ q ≤ m + 1 := by
    apply le_of_not_gt
    intro bad
    have e := Nat.pow_lt_pow_left bad hr
    rw [← pow_mul] at e
    exact (not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0 < 2)
      (show q * r ≤ m from Nat.div_mul_le_self _ _)).trans h)) e
  have hm : m + 1 ≤ (q + 1) * r := (Nat.div_lt_iff_lt_mul hr').mp (Nat.lt_succ_self q)
  by_contra! hbad
  have hl : 2 * l + 2 ≤ q := (Nat.le_div_iff_mul_le hr').mpr hbad.le
  have he : q + 1 < 2 ^ (q - l) := by
    have ht := twice_le_two_pow (q - l)
    omega
  have ht : (q + 1) * r < 2 ^ q := calc
    _ ≤ (q + 1) * 2 ^ l := Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _)
    _ < 2 ^ (q - l) * 2 ^ l := Nat.mul_lt_mul_of_pos_right he (by positivity)
    _ = 2 ^ q := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  exact (not_lt_of_ge (hq.trans hm)) ht

end LogRankSignedRectangleAndTensorSystems
