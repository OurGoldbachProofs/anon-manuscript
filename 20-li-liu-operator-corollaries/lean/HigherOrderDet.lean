import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace HigherOrderDet

/-- Rayleigh quotient of the clamped polynomial, by its consecutive ratio. -/
def ray : ℕ → ℚ
  | 0 => 1
  | n+1 => ray n * ((2*(n:ℚ)+3)/(2*(n+1)*(4*n+3)*(4*n+5)))

/-- Jacobi norm bound, by its consecutive ratio. -/
def major : ℕ → ℚ
  | 0 => 1
  | n+1 => major n / (4*(2*(n:ℚ)+2)*(2*n+1))

theorem rayPos (n : ℕ) : 0 < ray n := by
  induction n with
  | zero => norm_num [ray]
  | succ n ih =>
    rw [ray]
    positivity

theorem majorPos (n : ℕ) : 0 < major n := by
  induction n with
  | zero => norm_num [major]
  | succ n ih =>
    rw [major]
    positivity

theorem ratio (n : ℕ) :
    ray (n+1) / major (n+1) = ray n / major n *
      (1 - 3 / ((4*(n:ℚ)+3)*(4*n+5))) := by
  have h := majorPos n
  rw [ray,major]
  field_simp
  ring

theorem sandwich (n : ℕ) :
    1/2 + 3 / (2*(4*(n:ℚ)+3)) ≤ ray n / major n ∧ ray n / major n ≤ 1 := by
  induction n with
  | zero => norm_num [ray,major]
  | succ n ih =>
    rw [ratio]
    have p : 0 ≤ (n:ℚ) := by positivity
    have e : 0 ≤ ray n / major n * (3 / ((4*(n:ℚ)+3)*(4*n+5))) :=
      mul_nonneg (div_nonneg (rayPos n).le (majorPos n).le) (by positivity)
    have f := mul_le_mul_of_nonneg_right ih.2
      (show 0 ≤ 3 / ((4*(n:ℚ)+3)*(4*n+5)) by positivity)
    push_cast
    have d : 1/2 + 3 / (2*(4*((n:ℚ)+1)+3)) ≤
        1/2 + 3 / (2*(4*(n:ℚ)+3)) - 3 / ((4*n+3)*(4*n+5)) := by
      field_simp
      linarith
    constructor <;> linarith only [d,f,e,ih.1,ih.2]

theorem rootDetector (n : ℕ) (threshold norm : ℚ)
    (floorBound : ray n ≤ norm) (good : threshold < major n / 2) :
    threshold < norm := by
  have h := (le_div_iff₀ (majorPos n)).mp (sandwich n).1
  have e : 0 ≤ 3 / (2*(4*(n:ℚ)+3)) * major n :=
    mul_nonneg (by positivity) (majorPos n).le
  linarith

theorem nextStep (n : ℕ) (t : ℚ) (fail : ray (n+1) ≤ t) :
    ray n ≤ 32 * ((n:ℚ)+1)^2 * t := by
  have d : 2*((n:ℚ)+1)*(4*n+3)*(4*n+5) ≤ 32 * (n+1)^2 * (2*n+3) := by
    have p : 0 ≤ (n:ℚ) := by positivity
    linarith only [p, sq_nonneg (n:ℚ), show 0 ≤ (n:ℚ)^3 by positivity]
  apply le_trans _ (mul_le_mul_of_nonneg_left fail (by positivity : 0 ≤ 32*((n:ℚ)+1)^2))
  rw [ray, ← mul_assoc, ← mul_div_assoc]
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right d (rayPos n).le]

theorem clampedCutoff (n : ℕ) (t : ℚ) (fail : ray (n+1) ≤ t) :
    major n ≤ 64 * ((n:ℚ)+1)^2 * t := by
  have h := (le_div_iff₀ (majorPos n)).mp (sandwich n).1
  have e := mul_nonneg (show 0 ≤ 3/(2*(4*(n:ℚ)+3)) by positivity) (majorPos n).le
  linarith only [nextStep n t fail, h,e]

/-- Sum-of-squares count for singular values above a strict threshold. -/
theorem tailCount {ι : Type} (I : Finset ι) (s : ι → ℝ)
    (a t H : ℝ) (pos : 0 ≤ H) (ht : 0 < t) (ha : 0 ≤ a)
    (cap : ∀ i ∈ I, t < s i)
    (hs : ∑ i ∈ I, s i ^ 2 ≤ a^2 * H) (h : a ≤ t) :
    (I.card : ℝ) ≤ H := by
  have v : (I.card : ℝ) * t^2 ≤ ∑ i ∈ I, s i ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun i e => pow_le_pow_left₀ ht.le (cap i e).le 2
  have k := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha h 2) pos
  exact (mul_le_mul_iff_left₀ (pow_pos ht 2)).mp (by linarith)

theorem slopeBranch (m j : ℚ) (e : (8*m-1)*j = 4/5) :
    1-(3/5+j/2)-(4*m-2)*j = j := by linarith

theorem secondOrder :
    1+(4:ℚ)/75 = 79/75 ∧ 1/20 < (4:ℚ)/75 ∧ (79:ℚ)/75 < 59/56 := by
  norm_num

theorem jointExponent (k r u : ℚ) (h : k+r+u > 7/3) :
    0 < k+r+u-7/3 := by linarith

end HigherOrderDet
#print axioms HigherOrderDet.rayPos
#print axioms HigherOrderDet.majorPos
#print axioms HigherOrderDet.ratio
#print axioms HigherOrderDet.sandwich
#print axioms HigherOrderDet.rootDetector
#print axioms HigherOrderDet.nextStep
#print axioms HigherOrderDet.clampedCutoff
#print axioms HigherOrderDet.tailCount
#print axioms HigherOrderDet.slopeBranch
#print axioms HigherOrderDet.secondOrder
#print axioms HigherOrderDet.jointExponent
