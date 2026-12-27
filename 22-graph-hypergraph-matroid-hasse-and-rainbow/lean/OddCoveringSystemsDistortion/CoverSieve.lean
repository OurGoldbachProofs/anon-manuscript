import Mathlib
import OddCoveringSystemsDistortion.CoverMoments
import OddCoveringSystemsDistortion.CoverCriterion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddCoveringSystemsDistortion

def pairFactor (s : Stage) : ℚ :=
  ∑ i ∈ Finset.range (s.2.1 + 1), ∑ j ∈ Finset.range (s.2.1 + 1), capR s (max i j)

def firstFactor (s : Stage) : ℚ := ∑ i ∈ Finset.range (s.2.1 + 1), capR s i

def pairBound : List Stage → ℚ
  | [] => 1
  | s :: t => pairFactor s * pairBound t

def firstBound : List Stage → ℚ
  | [] => 1
  | s :: t => firstFactor s * firstBound t

variable {s : Stage} {t : List Stage} {i j : ℕ}

theorem pairBound_nonneg (hv : Valid t) : 0 ≤ pairBound t := by
  induction t with
  | nil => exact zero_le_one
  | cons s t ih =>
    rw [pairBound]
    exact mul_nonneg (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => capR_nonneg hv _) (ih (valid_tail hv))

theorem firstBound_nonneg (hv : Valid t) : 0 ≤ firstBound t := by
  induction t with
  | nil => exact zero_le_one
  | cons s t ih =>
    rw [firstBound]
    exact mul_nonneg (Finset.sum_nonneg fun _ _ => capR_nonneg hv _) (ih (valid_tail hv))

theorem column_pair (L : List Class) (hv : Valid (s :: t))
    (hi : i ≤ s.2.1) (hj : j ≤ s.2.1) (a b : ℕ → ℕ) :
    expect L (s :: t) (fun z => column s t i a z * column s t j b z) ≤
    capR s (max i j) * expect L t (fun x => tally t a x * tally t b x) := by
  rw [expect_cons L hv, ← expect_mul]
  apply expect_mono L (valid_tail hv)
  intro x
  simp only [column, tally, Finset.sum_mul_sum]
  simp only [Finset.mul_sum, mean_sum]
  exact Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn =>
    pair_step L hv hi hj (Nat.mem_divisors.mp hm).1 (Nat.mem_divisors.mp hn).1 _ _ x

theorem column_single (L : List Class) (hv : Valid (s :: t))
    (hi : i ≤ s.2.1) (a : ℕ → ℕ) :
    expect L (s :: t) (column s t i a) ≤ capR s i * expect L t (tally t a) := by
  rw [expect_cons L hv, ← expect_mul]
  apply expect_mono L (valid_tail hv)
  intro x
  simp only [column, tally, Finset.mul_sum, mean_sum]
  apply Finset.sum_le_sum
  intro m hm
  have h := pair_step L hv hi (Nat.zero_le _) (Nat.mem_divisors.mp hm).1 (one_dvd _)
    (a m) 0 x
  have h1 (n : ℕ) : mark 1 0 n = 1 := by simp [mark, bitR, Nat.mod_one]
  simpa only [pow_zero, mul_one, max_eq_left (Nat.zero_le _), h1] using h

theorem tally_pair (L : List Class) (hv : Valid t) (a b : ℕ → ℕ) :
    expect L t (fun x => tally t a x * tally t b x) ≤ pairBound t := by
  induction t generalizing a b with
  | nil => simp [expect_nil, tally, sizeQ, pairBound]
           simp [mark, bitR, Nat.mod_one]
  | cons s t ih =>
    apply (expect_mono L hv (fun x =>
      mul_le_mul (tally_expand hv a x) (tally_expand hv b x) (tally_nonneg _ _ _)
        (Finset.sum_nonneg fun _ _ => column_nonneg _ _ _ _ _))).trans
    rw [pairBound, pairFactor]
    simp only [Finset.sum_mul_sum]
    simp only [Finset.sum_mul, expect_sum]
    exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
      (column_pair L hv (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) _ _).trans
        (mul_le_mul_of_nonneg_left (ih (valid_tail hv) _ _) (capR_nonneg hv _))

theorem tally_first (L : List Class) (hv : Valid t) (a : ℕ → ℕ) :
    expect L t (tally t a) ≤ firstBound t := by
  induction t generalizing a with
  | nil => simp [expect_nil, tally, sizeQ, firstBound]
           simp [mark, bitR, Nat.mod_one]
  | cons s t ih =>
    apply (expect_mono L hv (tally_expand hv a)).trans
    rw [firstBound, firstFactor, Finset.sum_mul, expect_sum]
    exact Finset.sum_le_sum fun i hi =>
      (column_single L hv (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) _).trans
        (mul_le_mul_of_nonneg_left (ih (valid_tail hv) _) (capR_nonneg hv _))

theorem first_moment {L : List Class} (hd : Distinct L) (hv : Valid (s :: t)) :
    expect L t (alpha L s t) ≤ stripSum s * firstBound t := by
  apply (expect_mono L (valid_tail hv) (alpha_le hd hv)).trans
  unfold envelope
  rw [expect_sum, stripSum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [expect_mul]
  exact mul_le_mul_of_nonneg_left (tally_first L (valid_tail hv) _) (by positivity)

theorem second_moment {L : List Class} (hd : Distinct L) (hv : Valid (s :: t)) :
    expect L t (fun x => alpha L s t x ^ 2) ≤ stripSum s ^ 2 * pairBound t := by
  apply (expect_mono L (valid_tail hv) (fun x =>
    pow_le_pow_left₀ (alpha_bounds L hv x).1 (alpha_le hd hv x) 2)).trans
  simp only [envelope, sq, stripSum, Finset.sum_mul_sum]
  simp only [expect_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  simp_rw [mul_mul_mul_comm (1 / (s.1 : ℚ) ^ (i+1)) _ (1 / (s.1 : ℚ) ^ (j+1)), expect_mul]
  exact mul_le_mul_of_nonneg_left (tally_pair L (valid_tail hv) _ _) (by positivity)

def momentCost (s : Stage) (t : List Stage) : ℚ :=
  min (stripSum s * firstBound t)
    (1 / (4 * s.2.2 * (1 - s.2.2)) * (stripSum s ^ 2 * pairBound t))

theorem moment_step {L : List Class} (hd : Distinct L) (hv : Valid (s :: t)) :
    stageMass L s t ≤ momentCost s t := by
  obtain ⟨_,_,hd₁,hd₂,_⟩ := valid_cons.mp hv
  have h : 0 < 1 - s.2.2 := by linarith
  exact le_min ((stage_first L hv).trans (first_moment hd hv))
    ((stage_second L hv).trans (mul_le_mul_of_nonneg_left (second_moment hd hv)
      (by positivity)))

theorem moment_total {L : List Class} (hd : Distinct L) (hv : Valid t) :
    lossSum L t ≤ budget momentCost t := by
  induction t with
  | nil => exact le_rfl
  | cons s t ih =>
    rw [lossSum, budget]
    exact add_le_add (ih (valid_tail hv)) (moment_step hd hv)

/-- A residue-independent finite certificate for any positive common period. -/
theorem moment_certificate {L : List Class} (hp : Proper L) (hd : Distinct L) (hv : Valid t)
    (hq : ∀ c ∈ L, c.2 ∣ sizeQ t) (small : budget momentCost t < 1) :
    (uncovered L (sizeQ t)).Nonempty :=
  nonempty_by_distortion hp hv hq ((moment_total hd hv).trans_lt small)

end OddCoveringSystemsDistortion

#print axioms OddCoveringSystemsDistortion.pairBound_nonneg
#print axioms OddCoveringSystemsDistortion.firstBound_nonneg
#print axioms OddCoveringSystemsDistortion.column_pair
#print axioms OddCoveringSystemsDistortion.column_single
#print axioms OddCoveringSystemsDistortion.tally_pair
#print axioms OddCoveringSystemsDistortion.tally_first
#print axioms OddCoveringSystemsDistortion.first_moment
#print axioms OddCoveringSystemsDistortion.second_moment
#print axioms OddCoveringSystemsDistortion.moment_step
#print axioms OddCoveringSystemsDistortion.moment_total
#print axioms OddCoveringSystemsDistortion.moment_certificate
