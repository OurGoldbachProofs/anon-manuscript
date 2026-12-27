import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Adelic

open scoped MatrixGroups
open Matrix Matrix.SpecialLinearGroup

variable {R : Type*} [Ring R] {p : ℕ}

theorem centralDvdMul {a b : R} {m n : ℕ} (ha : (p : R)^m ∣ a)
    (hb : (p : R)^n ∣ b) : (p : R)^(m+n) ∣ a*b := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  refine ⟨u*v, ?_⟩
  rw [pow_add, mul_assoc, ← mul_assoc u, ← ((Nat.cast_commute p u).pow_left n).eq,
    mul_assoc, mul_assoc]

/-- The endpoint term of the binomial expansion has two square factors. -/
theorem higherTerm (hp : p.Prime) (h5 : 5 ≤ p) {x : R} {n i : ℕ}
    (hs : (p : R)^(n+1) ∣ x^2) (lo : 2 ≤ i) (hi : i ≤ p) :
    (p : R)^(n+2) ∣ x^i * (p.choose i : R) := by
  rcases hi.eq_or_lt with h | h
  · subst i
    refine dvd_mul_of_dvd_left (dvd_trans ?_ (pow_dvd_pow x (show 2+2 ≤ p by omega))) _
    rw [pow_add x]
    exact dvd_trans (pow_dvd_pow (p : R) (show n+2 ≤ n+1+(n+1) by omega))
      (centralDvdMul hs hs)
  · have hd : (p : R)^1 ∣ (p.choose i : R) := by
      rw [pow_one]
      exact Nat.cast_dvd_cast (hp.dvd_choose_self (by omega) h)
    exact centralDvdMul (m := n+1) (n := 1) (dvd_trans hs (pow_dvd_pow x lo)) hd

theorem singleStep (hp : p.Prime) (h5 : 5 ≤ p) {x : R} {n : ℕ}
    (hs : (p : R)^(n+1) ∣ x^2) :
    (p : R)^(n+2) ∣ (x + 1)^p - 1 - (p : R)*x := by
  rw [(Commute.one_right x).add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, mul_one]
  have h : p - 1 + 1 = p := by omega
  conv => rhs; lhs; lhs; lhs; arg 1; rw [← h]
  rw [Finset.sum_range_succ']
  simp only [zero_add, pow_one, Nat.choose_one_right, add_sub_cancel_right,
    (Nat.cast_commute p x).eq]
  refine Finset.dvd_sum fun i hi => higherTerm hp h5 hs (by omega) ?_
  have := Finset.mem_range.mp hi
  omega

end SerreUniformitySiegelAndNonSplitCartan.Adelic
