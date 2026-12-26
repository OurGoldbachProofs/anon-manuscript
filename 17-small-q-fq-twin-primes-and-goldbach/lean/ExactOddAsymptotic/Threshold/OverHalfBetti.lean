import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import ExactOddAsymptotic.Threshold.OverHalfFields

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExactOddAsymptotic.Threshold.OverHalf

theorem prime_filter (q : ℕ) : q ∈ smallPrimes ↔ 5 ≤ q ∧ q < 1087 ∧ Nat.Prime q := by
  simp only [smallPrimes, List.mem_filter, List.mem_range', noDivisor, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, Nat.prime_def_le_sqrt,
    Nat.le_sqrt, Nat.dvd_iff_mod_eq_zero, sq]
  constructor
  · rintro ⟨⟨k,h₁,h₂⟩,h⟩
    refine ⟨by omega,by omega,by omega,?_⟩
    intro m hm he
    have hm' : m < 34 := by
      by_contra! hn
      have p := Nat.mul_le_mul hn hn
      omega
    have ht := h (m-2) (by omega)
    rw [Nat.sub_add_cancel hm] at ht
    exact ht.resolve_left (not_lt.mpr he)
  · rintro ⟨h₁,h₂,_,h⟩
    refine ⟨⟨q-5,by omega,by omega⟩,?_⟩
    intro k _
    exact or_iff_not_imp_left.mpr fun hn => h (k+2) (by omega) (le_of_not_gt hn)

def cTwo (n m d : ℕ) := (m-1).choose d * (n+m-2).choose (2*m-3)
def leg (n m d : ℕ) := (m-2).choose d * (n+m-2).choose (2*m-3)
def cOne (n m d : ℕ) :=
  ∑ j ∈ Finset.range (m-1), if j ≤ d then
    (m-1-j).choose (d-j) * (n+m-2-j).choose (2*m-2-j) else 0

theorem cZero (n m d : ℕ) (hm : 2 ≤ m) (hd : m ≤ d) : cOne n m d = 0 ∧ cTwo n m d = 0 := by
  constructor
  · apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    rw [ite_eq_left (by omega : j ≤ d), Nat.choose_eq_zero_of_lt (by omega : m-1-j < d-j), zero_mul]
  · unfold cTwo
    rw [Nat.choose_eq_zero_of_lt (by omega : m-1 < d), zero_mul]

theorem hook_split (n m d : ℕ) (hm : 2 ≤ m) :
    cTwo n m (d+1) = leg n m d + leg n m (d+1) := by
  unfold cTwo leg
  rw [show m-1 = (m-2)+1 by omega, Nat.choose_succ_succ, add_mul]

theorem erased_leg_cost (n m d : ℕ) (hm : 2 ≤ m) :
    (m-1) * leg n m d = (m-1-d) * cTwo n m d := by
  have k : (m-2).choose d * (m-1) = (m-1).choose d * (m-1-d) := by
    rw [show m-1 = m-2+1 by omega]
    exact Nat.choose_mul_succ_eq _ _
  unfold leg cTwo
  rw [← mul_assoc, ← mul_assoc, mul_comm (m-1) _, k, mul_comm _ (m-1-d)]

theorem telescoping {R : Type} [CommRing R] (a b : R) (r : ℕ) :
    (a-b) * (∑ j ∈ Finset.range r, b^j * a^(r-1-j)) = a^r - b^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ]
    have h : ∑ j ∈ Finset.range r, b^j * a^(r+1-1-j) =
        a * ∑ j ∈ Finset.range r, b^j * a^(r-1-j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [show r+1-1-j = (r-1-j)+1 by omega, pow_succ]
      ring
    rw [h, show r+1-1-r = 0 by omega, pow_zero, mul_one]
    rw [mul_add, mul_left_comm (a-b) a _, ih]
    ring

theorem cOne_generating {R : Type} [CommRing R] (x y : R) (r : ℕ) :
    (1+x) * (y * (x+y) * (∑ j ∈ Finset.range r, (x*(1-y))^j * (x+y)^(r-1-j))) =
      (x+y)^(r+1) - (x+y)*(x*(1-y))^r := by
  have h := telescoping (x+y) (x*(1-y)) r
  rw [show x+y-x*(1-y) = (1+x)*y by ring] at h
  rw [show (1+x) * (y * (x+y) * (∑ j ∈ Finset.range r, (x*(1-y))^j * (x+y)^(r-1-j))) =
    (x+y) * ((1+x)*y * (∑ j ∈ Finset.range r, (x*(1-y))^j * (x+y)^(r-1-j))) by ring, h]
  ring

end ExactOddAsymptotic.Threshold.OverHalf
