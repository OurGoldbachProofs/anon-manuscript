import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveUnlikelyIntersections.ParameterCenters

variable {K : Type*} [Field K]

/-- Start after one step, with offset u equal to the first power of the mark. -/
noncomputable def orbitPolynomial (d : ℕ) (u : K) : ℕ → Polynomial K
  | 0 => Polynomial.X + Polynomial.C u
  | n+1 => (orbitPolynomial d u n)^d + Polynomial.X

theorem evaluate (d : ℕ) (a c : K) (n : ℕ) :
    (orbitPolynomial d (a^d) n).eval c = (fun x => x^d+c)^[n+1] a := by
  induction n with
  | zero => simp [orbitPolynomial, add_comm]
  | succ n ih =>
    rw [orbitPolynomial, Polynomial.eval_add, Polynomial.eval_pow, ih,
      Polynomial.eval_X, Function.iterate_succ_apply' _ (n+1)]

theorem strict_growth {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    1 < d*d^n :=
  lt_of_lt_of_le (by omega : 1 < d)
    (Nat.le_mul_of_pos_right d (pow_pos (by omega) _))

theorem degree {d : ℕ} (hd : 2 ≤ d) (u : K) (n : ℕ) :
    (orbitPolynomial d u n).natDegree = d^n := by
  induction n with
  | zero => simp [orbitPolynomial]
  | succ n ih =>
    have hm : (Polynomial.X : Polynomial K).natDegree <
        ((orbitPolynomial d u n)^d).natDegree := by
      rw [Polynomial.natDegree_X, Polynomial.natDegree_pow, ih]
      exact strict_growth hd n
    rw [orbitPolynomial, Polynomial.natDegree_add_eq_left_of_natDegree_lt hm,
      Polynomial.natDegree_pow, ih, pow_succ']

theorem monic {d : ℕ} (hd : 2 ≤ d) (u : K) (n : ℕ) :
    (orbitPolynomial d u n).Monic := by
  induction n with
  | zero => exact Polynomial.monic_X_add_C _
  | succ n ih =>
    rw [orbitPolynomial]
    apply (ih.pow d).add_of_left
    apply Polynomial.degree_lt_degree
    rw [Polynomial.natDegree_X, Polynomial.natDegree_pow, degree hd]
    exact strict_growth hd n

theorem next_step {d : ℕ} (hd : 2 ≤ d) (u : K) (n : ℕ) :
    (orbitPolynomial d u (n+1)).nextCoeff =
    d • (orbitPolynomial d u n).nextCoeff + (Polynomial.X : Polynomial K).coeff (d*d^n-1) := by
  have hp : 0 < (orbitPolynomial d u (n+1)).natDegree := by
    rw [degree hd]
    exact pow_pos (by omega) _
  have hq : 0 < ((orbitPolynomial d u n)^d).natDegree := by
    rw [Polynomial.natDegree_pow, degree hd]
    exact lt_trans Nat.zero_lt_one (strict_growth hd n)
  rw [← (monic hd u n).nextCoeff_pow, Polynomial.nextCoeff_of_natDegree_pos hp,
    Polynomial.nextCoeff_of_natDegree_pos hq, degree hd, pow_succ',
    Polynomial.natDegree_pow, degree hd, orbitPolynomial, Polynomial.coeff_add]

theorem next_difference {d : ℕ} (hd : 2 ≤ d) (u v : K) (n : ℕ) :
    (orbitPolynomial d u n).nextCoeff - (orbitPolynomial d v n).nextCoeff =
    (d : K)^n * (u-v) := by
  induction n with
  | zero => simp [orbitPolynomial, Polynomial.nextCoeff_X_add_C]
  | succ n ih =>
    rw [next_step hd u, next_step hd v, add_sub_add_right_eq_sub,
      ← smul_sub, ih, nsmul_eq_mul, pow_succ', mul_assoc]

theorem separation_coefficient {d : ℕ} (hd : 2 ≤ d) (u v : K) (n : ℕ) :
    (orbitPolynomial d u n - orbitPolynomial d v n).coeff (d^n-1) =
    (d : K)^n * (u-v) := by
  have hp : ∀ w : K, 0 < (orbitPolynomial d w n).natDegree := by
    intro w
    rw [degree hd]
    exact pow_pos (by omega) _
  rw [Polynomial.coeff_sub, ← next_difference hd u v,
    Polynomial.nextCoeff_of_natDegree_pos (hp u), Polynomial.nextCoeff_of_natDegree_pos (hp v),
    degree hd, degree hd]

theorem center_two {c : K} (d : ℕ) (hd : d ≠ 0) (hc : c ≠ 0) (h : c^d = -c) :
    (fun x => x^d+c)^[2] 0 = 0 ∧ (0 : K)^d+c ≠ 0 := by
  rw [Function.iterate_succ_apply', Function.iterate_one]
  simp [hd, h, hc]

end EffectiveUnlikelyIntersections.ParameterCenters

#print axioms EffectiveUnlikelyIntersections.ParameterCenters.evaluate
#print axioms EffectiveUnlikelyIntersections.ParameterCenters.strict_growth
#print axioms EffectiveUnlikelyIntersections.ParameterCenters.degree
#print axioms EffectiveUnlikelyIntersections.ParameterCenters.monic
#print axioms EffectiveUnlikelyIntersections.ParameterCenters.next_step
#print axioms EffectiveUnlikelyIntersections.ParameterCenters.next_difference
#print axioms EffectiveUnlikelyIntersections.ParameterCenters.separation_coefficient
#print axioms EffectiveUnlikelyIntersections.ParameterCenters.center_two
