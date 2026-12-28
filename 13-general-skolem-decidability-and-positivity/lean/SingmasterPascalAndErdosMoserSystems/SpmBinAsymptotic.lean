module

public import SingmasterPascalAndErdosMoserSystems.SpmBinLogBound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm

theorem square_dominated {a : ℕ} (ha : 4 ≤ a) : a ^ 2 ≤ 2 ^ a := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ i hi ih =>
    rw [pow_succ 2]
    nlinarith only [hi, ih]

/-- Allocate a column scale and a prefix length simultaneously. -/
theorem choose_scales {J r : ℕ} (hr : 0 < r) (hj : (32 * r) ^ 3 ≤ J) :
    ∃ a b : ℕ, 0 < b ∧ b + 3 * a ≤ J ∧
      8 * r * J ≤ (8 * r + 2) * b ∧ 24 * r * J ≤ 2 ^ a := by
  let q := 32 * r
  let a := J / q + 1
  have hq : 32 ≤ q := by unfold q; omega
  have qa : q ^ 2 ≤ a := by
    have := (Nat.le_div_iff_mul_le (show 0 < q by omega)).mpr
      (show q ^ 2 * q ≤ J by rw [← pow_succ]; exact hj)
    unfold a
    omega
  have jq : q ≤ J := le_trans (Nat.le_self_pow (by decide : 3 ≠ 0) q) hj
  have ap : 4 ≤ a := by nlinarith only [qa, hq]
  have aj : q * a ≤ 2 * J := by
    unfold a
    rw [mul_add, mul_one]
    have := Nat.mul_div_le J q
    omega
  have ha : 32 * a ≤ 2 * J := le_trans (Nat.mul_le_mul_right a hq) aj
  have jr : J ≤ q * a := (Nat.lt_mul_div_succ J (by omega : 0 < q)).le
  refine ⟨a, J - 3 * a, by omega, by omega, ?_, ?_⟩
  · have p : (24 * r + 6) * a ≤ 2 * J :=
      le_trans (Nat.mul_le_mul_right a (by unfold q; omega)) aj
    rw [Nat.mul_sub]
    have p' : 8 * r * J + (8 * r + 2) * (3 * a) ≤ (8 * r + 2) * J := by
      linarith only [p]
    exact Nat.le_sub_of_add_le p'
  · calc
      _ ≤ q * J := Nat.mul_le_mul_right _ (by unfold q; omega)
      _ ≤ q * (q * a) := Nat.mul_le_mul_left q jr
      _ = q ^ 2 * a := by ring
      _ ≤ a * a := Nat.mul_le_mul_right a qa
      _ ≤ 2 ^ a := by rw [← sq]; exact square_dominated ap

theorem scale_error {r J L b v X : ℕ} (h : X ≤ 2 * (L / b) + 6 * (L / v) + 2)
    (hb : 8 * r * J ≤ (8 * r + 2) * b) (hv : 24 * r * J ≤ v) (hl : v ≤ L) :
    r * J * X ≤ (2 * r + 1) * L := by
  have h1 := Nat.mul_le_mul_left (4 * r * J) h
  have h2 := Nat.mul_le_mul_right (L / b) hb
  have h3 := Nat.mul_le_mul_right (L / v) hv
  have h4 := Nat.mul_le_mul_left (8 * r + 2) (Nat.mul_div_le L b)
  linarith only [h1, h2, h3, h4, Nat.mul_div_le L v, hv, hl, Nat.zero_le (r * J)]

/-- Integer form of the estimate with leading constant two. For each r ≥ 1
it gives the coefficient 2 + 1/r beyond an explicit threshold in log log t. -/
theorem N_leading_constant {t r : ℕ} (ht : 1 < t) (hr : 0 < r)
    (hj : (32 * r) ^ 3 ≤ Nat.log 2 (Nat.log 2 t)) :
    r * Nat.log 2 (Nat.log 2 t) * N t ≤ (2 * r + 1) * Nat.log 2 t := by
  obtain ⟨a,b,hb,h,p,d⟩ := choose_scales hr hj
  have hl : 0 < Nat.log 2 t := (Nat.le_log_iff_pow_le (by decide : 1 < 2)
    (show t ≠ 0 by omega)).mpr (by simp; omega)
  have hv := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hl.ne').mp (show
    a ≤ Nat.log 2 (Nat.log 2 t) by omega)
  exact scale_error (N_budget ht hb h) p d hv

end Spm
