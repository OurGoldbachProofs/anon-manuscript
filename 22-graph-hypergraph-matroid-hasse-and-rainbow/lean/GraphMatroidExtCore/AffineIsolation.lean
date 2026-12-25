import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.BigOperators

namespace GraphMatroidExt
open Finset

theorem oneLower (n : ℕ) :
    2*(n : ℤ) - (n : ℤ)^2 ≤ if n % 2 = 1 then (1 : ℤ) else 0 := by
  split
  · nlinarith [sq_nonneg ((n : ℤ)-1)]
  · by_cases h : n = 0
    · simp [h]
    · have he : (2 : ℤ) ≤ n := by omega
      nlinarith

variable {X R : Type*} [Fintype R]
def loadTest (hit : R → X → Bool) (U : Finset X) (r : R) :=
  ∑ x ∈ U, (hit r x).toNat

/-- One-sided isolation from pairwise independent hits. M is the number of buckets. -/
theorem oddBuckets (hit : R → X → Bool) (U : Finset X)
    (M : ℤ) (hM : 0 < M) (lo : 2*(U.card : ℤ) ≤ M) (hi : M ≤ 4*(U.card : ℤ))
    (one : ∀ x, M * (∑ r, ((hit r x).toNat : ℤ)) = Fintype.card R)
    (two : ∀ x y, x ≠ y →
       M^2 * (∑ r, ((hit r x).toNat : ℤ) * (hit r y).toNat) = Fintype.card R) :
    (Fintype.card R : ℤ) ≤
      8 * ((univ.filter (fun r => loadTest hit U r % 2 = 1)).card : ℤ) := by
  classical
  let t := fun r => (loadTest hit U r : ℤ)
  let N := (Fintype.card R : ℤ)
  let h := fun r x => ((hit r x).toNat : ℤ)
  have ht (r) : t r = ∑ x ∈ U, h r x := by simp [t,loadTest,h]
  have e : M * ∑ r, t r = U.card * N := by
    simp_rw [ht]
    rw [sum_comm, mul_sum]
    simp [h,one,N]
  have e2 : M^2 * (∑ r, (t r)^2) = U.card * (U.card*N+(M-1)*N) := by
    simp_rw [sq (t _), ht, sum_mul_sum]
    rw [sum_comm,mul_sum]
    have key (x : X) (hx : x ∈ U) :
        M^2 * ∑ r, ∑ y ∈ U, h r x * h r y = U.card * N + (M-1)*N := by
      rw [sum_comm,mul_sum]
      have hh (y : X) : M^2 * (∑ r, h r x * h r y) =
          N + if x = y then (M-1)*N else 0 := by
        by_cases hy : x = y
        · subst y
          have hb (r) : h r x * h r x = h r x := by
            unfold h
            cases hit r x <;> simp
          simp_rw [hb]
          rw [sq, mul_assoc, show M * (∑ r, h r x) = N from one x, ite_eq_left trivial]
          ring
        · rw [ite_eq_right hy,add_zero]
          exact two _ _ hy
      simp_rw [hh,sum_add_distrib]
      simp [hx]
    rw [sum_congr rfl key]
    simp
  let D := ((univ.filter (fun r => loadTest hit U r % 2 = 1)).card : ℤ)
  have bound : 2*(∑ r, t r) - (∑ r, (t r)^2) ≤ D := by
    unfold D
    rw [← sum_boole, mul_sum, ← sum_sub_distrib]
    exact sum_le_sum fun r _ => oneLower _
  have h1 := mul_le_mul_of_nonneg_left bound (sq_nonneg M)
  have h2 : U.card * (M - U.card + 1) * N ≤ M^2 * D := by
    linear_combination h1 - 2*M*e + e2
  have h3 : M^2 ≤ 8 * (U.card * (M - U.card + 1)) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr lo)]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hM)
  change M^2 * N ≤ M^2 * (8 * D)
  nlinarith only [mul_le_mul_of_nonneg_right h3 (show 0 ≤ N by unfold N; positivity), h2]

end GraphMatroidExt
