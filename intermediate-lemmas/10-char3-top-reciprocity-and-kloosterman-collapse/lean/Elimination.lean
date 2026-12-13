import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination

open Polynomial
noncomputable section
namespace Top3

local notation "R" => Polynomial (ZMod 3)

def P (B C : R) := B ^ 3 - X * C ^ 3
def K (a B C : R) := C * a - B ^ 2
def V (a B C : R) := B * a - X * C ^ 2
def Q (a B : R) := a ^ 3 - X * B ^ 3

variable (A B C : R) (M : ℕ)

theorem gap : K (A + X ^ M) B C - K (A - X ^ M) B C = -(X ^ M) * C := by
  have h : (3 : R) = 0 := by simpa using CharP.cast_eq_zero R 3
  unfold K
  linear_combination (X ^ M * C) * h

/-- The inverse-free expression is an equality before reduction. -/
theorem productK : K (A + X ^ M) B C * K (A - X ^ M) B C =
    (C * A - B ^ 2) ^ 2 - C ^ 2 * X ^ (2 * M) := by
  rw [mul_comm 2 M, pow_mul]
  unfold K
  ring

theorem eliminate (β : R) (h : P B C ∣ C * β - B ^ 2) :
    P B C ∣ C ^ 2 * ((A - β) ^ 2 - X ^ (2 * M)) -
      K (A + X ^ M) B C * K (A - X ^ M) B C := by
  rw [productK]
  convert dvd_mul_of_dvd_left h (C * β + B ^ 2 - 2 * C * A) using 1
  ring

/-- Use twice, with a = A + X^M and a = A - X^M. -/
theorem vCongruence (a : R) : K a B C ∣ P B C - C * V a B C := by
  refine ⟨-B, ?_⟩
  unfold P V K
  ring

theorem cyclic (a : R) : K a B C ∣ a ^ 3 * P B C - B ^ 3 * Q a B := by
  refine ⟨-X * ((C * a) ^ 2 + C * a * B ^ 2 + B ^ 4), ?_⟩
  unfold K P Q
  ring

variable {A B C M}

theorem topDegree (hm : 1 ≤ M) (hb : B.natDegree ≤ M - 1) (hc : C.natDegree = M - 1)
    (hc0 : C ≠ 0) : (P B C).natDegree = 3 * M - 2 := by
  have hd : (X * C ^ 3).natDegree = 3 * M - 2 := by
    rw [natDegree_X_mul (pow_ne_zero 3 hc0), natDegree_pow]
    lia
  exact (natDegree_sub_eq_right_of_natDegree_lt (by rw [hd, natDegree_pow]; lia)).trans hd

theorem lockK {a : R} (ha : a.natDegree = M) (hm : 1 ≤ M) (hb : B.natDegree ≤ M - 1)
    (hc : C.natDegree = M - 1) (hc0 : C ≠ 0) :
    (K a B C).natDegree = 2 * M - 1 ∧
    (K a B C).leadingCoeff = C.leadingCoeff * a.leadingCoeff := by
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at ha
    lia
  have hd : (C * a).natDegree = 2 * M - 1 := by rw [natDegree_mul hc0 ha0]; lia
  have lt : (B ^ 2).natDegree < (C * a).natDegree := by rw [natDegree_pow, hd]; lia
  exact ⟨(natDegree_sub_eq_left_of_natDegree_lt lt).trans hd,
    (leadingCoeff_sub_of_degree_lt (degree_lt_degree lt)).trans (leadingCoeff_mul ..)⟩

theorem topLocks (ha : A.natDegree < M) (hb : B.natDegree ≤ M - 1)
    (hc : C.natDegree = M - 1) (hc0 : C ≠ 0) :
    (K (A + X ^ M) B C).natDegree = 2 * M - 1 ∧
    (K (A - X ^ M) B C).natDegree = 2 * M - 1 ∧
    (K (A + X ^ M) B C).leadingCoeff = C.leadingCoeff ∧
    (K (A - X ^ M) B C).leadingCoeff = -C.leadingCoeff := by
  have lt : A.natDegree < (X ^ M : R).natDegree := by rwa [natDegree_X_pow]
  have hp := lockK ((natDegree_add_eq_right_of_natDegree_lt lt).trans (natDegree_X_pow _))
    (by lia) hb hc hc0
  have hn := lockK ((natDegree_sub_eq_right_of_natDegree_lt lt).trans (natDegree_X_pow _))
    (by lia) hb hc hc0
  refine ⟨hp.1, hn.1, ?_, ?_⟩
  · rw [hp.2, leadingCoeff_add_of_degree_lt (degree_lt_degree lt)]
    simp
  · rw [hn.2, leadingCoeff_sub_of_degree_lt' (degree_lt_degree lt)]
    simp

end Top3
