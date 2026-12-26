import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GridIncidence

theorem tensorStep (x y : ℂ) :
    ‖x+y‖^2 + ‖x-y‖^2 = 2*(‖x‖^2+‖y‖^2) := by
  rw [parallelogram_law_with_norm ℂ]

theorem rankSelection (N B r : ℕ) (h : 2*B ≤ N) :
    N^r ≤ 2^r*(N-B)^r := by
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by omega) _

theorem arcIntersection (w d : ℝ) (hw : 0 ≤ w) (hd : 0 < d) :
    (w+d)*min 1 (w/d) ≤ 2*w := by
  rcases le_total d w with h|h
  · rw [min_eq_left ((one_le_div hd).mpr h)]
    linarith
  rw [min_eq_right ((div_le_one hd).mpr h), ← mul_div_assoc, div_le_iff₀ hd]
  nlinarith

theorem diagonalLower {ι : Type} (s : Finset ι) (v : ι → ℝ)
    (h : ∀ i ∈ s, 1/2 ≤ v i) :
    (s.card:ℝ) ≤ 2 * ∑ i ∈ s, v i := by
  have b : ∑ _i ∈ s, (1/2:ℝ) ≤ ∑ i ∈ s, v i := Finset.sum_le_sum h
  simp only [Finset.sum_const, nsmul_eq_mul] at b
  linarith

theorem sparseDeletion (m d k : ℝ)
    (hd : 1 ≤ d) (hk : k ≤ m/d) : k*d ≤ m :=
  (le_div_iff₀ (show (0:ℝ) < d by linarith)).mp hk

theorem completionMargin (r t d : ℝ) (hr : r ≤ 23/1000) (ht : t ≤ 3/1000)
    (hd : 476/1000 ≤ d) :
    2*(t+r)+6*r-d/2 ≤ -48/1000 ∧ 2*t+5*r-d/2 ≤ -117/1000 := by
  constructor <;> linarith

theorem fourthMomentGap :
    (82:ℝ)/35 - (2*(2/3)+1) = 1/105 ∧
    (7:ℝ)/6-23/80 < 9/10 := by norm_num

end GridIncidence
#print axioms GridIncidence.tensorStep
#print axioms GridIncidence.rankSelection
#print axioms GridIncidence.arcIntersection
#print axioms GridIncidence.diagonalLower
#print axioms GridIncidence.sparseDeletion
#print axioms GridIncidence.completionMargin
#print axioms GridIncidence.fourthMomentGap
