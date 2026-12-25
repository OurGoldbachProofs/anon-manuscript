import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.Finite.Polynomial

namespace GraphMatroidExt
open Polynomial

variable {K : Type*} [Field K]

/-- Evaluate the canonical representative of the truncated Taylor polynomial. -/
noncomputable def hasseStep (m n : ℕ) (x y : K) : K :=
  eval (y - x) (taylor x (X ^ n) %ₘ (X ^ m))

theorem hasseMonomial (p k a b : ℕ) [ExpChar K p] (hb : b < p ^ k) (x y : K) :
    hasseStep (p ^ k) (p ^ k * a + b) x y = (x ^ (p ^ k)) ^ a * y ^ b := by
  let m := p ^ k
  let P := X + C x
  have ht : P ^ m = X ^ m + C (x ^ m) := by
    rw [map_pow]
    exact add_pow_expChar_pow _ _ p k
  have he : X ^ m ∣ P ^ (m * a + b) - C (x ^ m) ^ a * P ^ b := by
    rw [pow_add, pow_mul, ht, ← sub_mul]
    apply dvd_mul_of_dvd_left
    have h := sub_dvd_pow_sub_pow (X ^ m + C (x ^ m)) (C (x ^ m)) a
    simpa only [add_sub_cancel_right] using h
  have hd : (C (x ^ m) ^ a * P ^ b).degree < (X ^ m : K[X]).degree := by
    apply degree_lt_degree
    rw [natDegree_X_pow]
    refine lt_of_le_of_lt natDegree_mul_le ?_
    rw [← map_pow, natDegree_C, zero_add]
    exact lt_of_le_of_lt natDegree_pow_le (by simpa [P] using hb)
  unfold hasseStep
  rw [taylor_X_pow, modByMonic_eq_of_dvd_sub (monic_X_pow m) he,
    (modByMonic_eq_self_iff (monic_X_pow m)).mpr hd]
  simp [P,m]

theorem hasseThreshold [Fintype K] (p k r : ℕ) [ExpChar K p]
    (hq : p ^ k * r = Fintype.card K) (hm : 1 < p ^ k) :
    (∀ x : K, x ^ (Fintype.card K + (p ^ k - 1)) - x ^ (p ^ k) = 0) ∧
    (X ^ (Fintype.card K) - X : K[X]) ≠ 0 ∧
    (∀ x y : K, hasseStep (p ^ k) (Fintype.card K + (p ^ k - 1)) x (y ^ r) =
      (x ^ (p ^ k)) ^ r * (y ^ r) ^ (p ^ k - 1)) := by
  refine ⟨fun x => ?_, sub_ne_zero.mpr ?_, fun x y => ?_⟩
  · rw [pow_add, FiniteField.pow_card, ← pow_succ', Nat.sub_add_cancel (by omega), sub_self]
  · intro h
    have he := congrArg natDegree h
    rw [natDegree_X_pow, natDegree_X] at he
    exact (ne_of_gt Fintype.one_lt_card) he
  · rw [← hq]
    exact hasseMonomial p k r _ (by omega) x _

theorem firstExcess [Fintype K] (m r : ℕ)
    (hq : m * r = Fintype.card K) (hm : 1 < m) :
    (X ^ r * (X ^ r) ^ (m - 1) - X : K[X]) ≠ 0 ∧
      (∀ y : K, y ^ r * (y ^ r) ^ (m - 1) - y = 0) := by
  have e : r * m = Fintype.card K := (mul_comm _ _).trans hq
  rw [← pow_succ', Nat.sub_add_cancel (by omega), ← pow_mul, e]
  constructor
  · intro h
    have he := congrArg natDegree (sub_eq_zero.mp h)
    rw [natDegree_X_pow, natDegree_X] at he
    exact (ne_of_gt Fintype.one_lt_card) he
  · intro y
    rw [← pow_succ', Nat.sub_add_cancel (by omega), ← pow_mul, e, FiniteField.pow_card, sub_self]

end GraphMatroidExt
