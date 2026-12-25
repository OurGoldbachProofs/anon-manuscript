import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MissingDigit

/-- Bound the paired kernel by its row costs before estimating any row. -/
theorem schur_rows {ι : Type*} (s : Finset ι) (K : ι → ι → ℝ) (x : ι → ℝ)
    (hn : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ K i j)
    (hs : ∀ i ∈ s, ∀ j ∈ s, K i j = K j i) :
    ∑ i ∈ s, ∑ j ∈ s, K i j * x i * x j ≤
        ∑ i ∈ s, x i ^ 2 * ∑ j ∈ s, K i j := by
  have h : ∑ i ∈ s, ∑ j ∈ s, K i j * x i * x j ≤
      ∑ i ∈ s, ∑ j ∈ s, (x i ^ 2 * K i j / 2 + x j ^ 2 * K j i / 2) := by
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
    rw [← hs i hi j hj]
    nlinarith only [mul_nonneg (hn i hi j hj) (sq_nonneg (x i - x j))]
  simp only [Finset.sum_add_distrib, ← Finset.sum_div] at h
  conv_rhs => arg 2; ext i; rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := s) (t := s) (f := fun i j => x j ^ 2 * K j i)] at h
  linarith

theorem absorb (E A B : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : E^2 ≤ A*E + B^2) : E ≤ A + B := by
  by_contra! hn
  nlinarith [mul_lt_mul_of_pos_left hn (show 0 < E by linarith),
    mul_le_mul_of_nonneg_right (show B ≤ E by linarith) hb]

theorem balance (r I : ℝ) (hi : 1/3 ≤ I) :
    let a := 6*r/(1+3*I)
    let d := r*(3*I-1)/(1+3*I)
    a*I-r = d ∧ (r-a*(1-I)/2)/2 = d := by
  have h : 0 < 1+3*I := by linarith
  dsimp
  constructor <;> field_simp <;> ring

/-- A linear minorant from the two endpoints. -/
theorem saving_chord (I : ℝ) (lo : 1/3 ≤ I) (hi : I ≤ 2109/5000) :
    (I-1/3)/6 ≤ (3*I-1)/(10*(1+3*I)) + (2109/5000-1/3)/6 - (2109/5000-3/8)/4 := by
  have h : 0 < 1+3*I := by linarith
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi), lo, hi]

theorem crossing :
    let I : ℚ := 2109/5000
    (I-3/8)/2 ≤ (3*I-1)/(5*(1+3*I)) := by norm_num

/-- Hölder with two different restriction exponents has a convex budget. -/
theorem moment_identity (u v p q delta r t : ℝ)
    (h : u+v=1) (hq : v*q=2) :
    (2-p*u)*delta-u*r-v*t =
      u*((4-p)*delta-r)+v*((4-q)*delta-t) := by
  linear_combination -4*delta*h + delta*hq

theorem optimum (h J D t : ℝ) (hh : 0 ≤ h) :
    min (h*t-J) (D-2*t) ≤ (h*D-2*J)/(h+2) := by
  rw [le_div_iff₀ (by linarith : 0 < h+2)]
  have a := min_le_left (h*t-J) (D-2*t)
  have b := min_le_right (h*t-J) (D-2*t)
  nlinarith only [a, mul_le_mul_of_nonneg_left b hh]

theorem decimal_margin (x r j : ℚ) (hx : 1216/100000 ≤ x)
    (hr : r ≤ 532884/100000000) (hj : j ≤ 4960/1000000) :
    29/10000 < (4*(x-r)-2*j)/6 := by linarith

end MissingDigit
#print axioms MissingDigit.schur_rows
#print axioms MissingDigit.absorb
#print axioms MissingDigit.balance
#print axioms MissingDigit.saving_chord
#print axioms MissingDigit.crossing
#print axioms MissingDigit.moment_identity
#print axioms MissingDigit.optimum
#print axioms MissingDigit.decimal_margin
