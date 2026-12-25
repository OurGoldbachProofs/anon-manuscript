module

public import Mathlib

@[expose] public section

namespace CentralZeroDensity

theorem complement_sign {v d : ℕ} (hs : Squarefree v)
    (ho : Odd (ArithmeticFunction.cardFactors v)) (hd : d ∈ v.divisors) :
    (ArithmeticFunction.moebius (v / d) : ℝ) = -(ArithmeticFunction.moebius d : ℝ) := by
  have dv := Nat.dvd_of_mem_divisors hd
  have sd := hs.squarefree_of_dvd dv
  have se := hs.squarefree_of_dvd (Nat.div_dvd_of_dvd dv)
  have h : ArithmeticFunction.moebius (v / d) * ArithmeticFunction.moebius d = -1 := by
    rw [ArithmeticFunction.moebius_apply_of_squarefree se,
      ArithmeticFunction.moebius_apply_of_squarefree sd, ← pow_add,
      ← ArithmeticFunction.cardFactors_mul se.ne_zero sd.ne_zero, Nat.div_mul_cancel dv,
      ho.neg_one_pow]
  have h' := congrArg (fun z : ℤ => z * ArithmeticFunction.moebius d) h
  rw [mul_assoc, ← pow_two, ArithmeticFunction.moebius_sq_eq_one_of_squarefree sd,
    mul_one, neg_one_mul] at h'
  exact_mod_cast h'

theorem complement_log {v d : ℕ} (hd : d ∈ v.divisors) :
    Real.log (Real.sqrt v / (↑(v / d : ℕ) : ℝ)) = -Real.log (Real.sqrt v / d) := by
  have hv : 0 < (v : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors hd)
  have h : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
  rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) h.ne',
    Real.log_div (by positivity) (by positivity), Real.log_div hv.ne' h.ne',
    Real.log_div (by positivity) h.ne', Real.log_sqrt hv.le]
  ring

theorem half_cut (v : ℕ) (hs : Squarefree v) (ho : Odd (ArithmeticFunction.cardFactors v))
    (hc : 3 ≤ ArithmeticFunction.cardFactors v) :
    ∑ d ∈ v.divisors, (ArithmeticFunction.moebius d : ℝ) *
      max 0 (Real.log (Real.sqrt v / d)) = 0 := by
  have hv : 0 < (v : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hs.ne_zero
  have hv1 : v ≠ 1 := by rintro rfl; simp at hc
  have hm : ∑ d ∈ v.divisors, (ArithmeticFunction.moebius d : ℝ) = 0 := by
    rw [← Int.cast_sum, ← ArithmeticFunction.coe_mul_zeta_apply,
      ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
    simp [hv1]
  have hn : ¬IsPrimePow v := by
    intro hp
    have h1 := ArithmeticFunction.cardFactors_eq_one_iff_prime.mpr
      (Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hs, hp⟩)
    omega
  have hl := ArithmeticFunction.sum_moebius_mul_log_eq (n := v)
  simp only [ArithmeticFunction.log_apply, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn,
    neg_zero] at hl
  let f (d : ℕ) := (ArithmeticFunction.moebius d : ℝ) * max 0 (Real.log (Real.sqrt v / d))
  have h : ∑ d ∈ v.divisors, (f d + f (v / d)) = 0 := by
    calc
      _ = ∑ d ∈ v.divisors, ((ArithmeticFunction.moebius d : ℝ) * Real.log (Real.sqrt v)
          - (ArithmeticFunction.moebius d : ℝ) * Real.log d) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdp : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
        dsimp [f]
        rw [complement_sign hs ho hd, complement_log hd,
          Real.log_div (by positivity) hdp.ne', neg_mul, ← sub_eq_add_neg, ← mul_sub, ← mul_sub]
        congr 1
        grind
      _ = 0 := by rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hm, hl]; ring
  rw [Finset.sum_add_distrib, Nat.sum_div_divisors v f] at h
  change v.divisors.sum f = 0
  linarith

theorem block_det (c : ℝ) :
    Matrix.det !![1-c, -c; c, 1-c] = 1 - 2*c + 2*c^2 ∧
    (1:ℝ)/2 ≤ 1 - 2*c + 2*c^2 := by
  constructor
  · rw [Matrix.det_fin_two_of]; ring
  · nlinarith only [sq_nonneg (2*c-1)]

theorem conjugate_det (c : ℝ) :
    Matrix.det !![1-(c:ℂ)+Complex.I*c, 0; 0, 1-(c:ℂ)-Complex.I*c] =
      ((1 - 2*c + 2*c^2 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two_of]
  push_cast
  linear_combination -(c:ℂ)^2 * Complex.I_sq

#print axioms complement_sign
#print axioms complement_log
#print axioms half_cut
#print axioms block_det
#print axioms conjugate_det

end CentralZeroDensity
