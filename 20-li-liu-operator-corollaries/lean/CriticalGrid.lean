import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CriticalGrid

theorem kernelPair (x y : ℝ) :
    2*x^3*y^3 ≤ x^4*y^2+x^2*y^4 := by
  linarith only [sq_nonneg (x*y*(x-y))]

theorem symmetricFourth {ι : Type} (s : Finset ι) (x : ι → ℝ)
    (K : ι → ι → ℝ) (B : ℝ) (hs : ∀ i j, K i j = K j i)
    (hn : ∀ i j, 0 ≤ K i j)
    (hr : ∀ i ∈ s, ∑ j ∈ s, (x j)^2 * K i j ≤ B) :
    ∑ i ∈ s, ∑ j ∈ s, (x i)^3 * (x j)^3 * K i j ≤
      (∑ i ∈ s, (x i)^4) * B := by
  let f := fun i j => (x i)^4*(x j)^2*K i j
  have hu : ∑ i ∈ s, ∑ j ∈ s, f i j ≤ (∑ i ∈ s, (x i)^4)*B := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    simp only [f, mul_assoc, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hr i hi) (by positivity)
  have he : ∑ i ∈ s, ∑ j ∈ s, f j i = ∑ i ∈ s, ∑ j ∈ s, f i j :=
    Finset.sum_comm
  have ha : 2*(∑ i ∈ s, ∑ j ∈ s, (x i)^3*(x j)^3*K i j) ≤
      ∑ i ∈ s, ∑ j ∈ s, (f i j + f j i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    dsimp [f]
    rw [hs j i]
    linarith only [mul_le_mul_of_nonneg_right (kernelPair (x i) (x j)) (hn i j)]
  simp only [Finset.sum_add_distrib] at ha
  linarith only [hu, he, ha]

theorem primitiveGap (j w h k : ℝ)
    (hj : 121/100 ≤ j) (hw : w ≤ 126/100)
    (hh : 4/5 ≤ h) (hk : h ≤ k+(w-j)) :
    2-k ≤ 5/4 := by linarith

theorem lowDenominator (p : ℝ) (hp : 1/2 ≤ p) :
    3+21/100+p ≤ 3+3*p/2-1/25 := by linarith

theorem sparseEnvelope (p : ℝ) (hp : 1/2 ≤ p) :
    2*(2-p)+3+3*p/2 ≤ 27/4 := by linarith

theorem fourLogs (k : ℝ) (hk : 2 ≤ k) : 2-3+(2-k) ≤ -1 := by linarith

theorem realImaginary (a b t : ℝ) (ha : 0 ≤ a)
    (h : a+b=6*t) (h' : t^2 ≤ a*b) : b ≤ 34*a := by
  by_contra! hc
  have hp := mul_pos (sub_pos.mpr hc) (show 0 < b by linarith)
  nlinarith only [h', hp, sq_nonneg a, congrArg (fun x : ℝ => x^2) h]

theorem hsPullback (s : ℝ) (h : s ≤ 19/8) : s-2-1 ≤ -(5/8) := by linarith

end CriticalGrid

#print axioms CriticalGrid.kernelPair
#print axioms CriticalGrid.symmetricFourth
#print axioms CriticalGrid.primitiveGap
#print axioms CriticalGrid.lowDenominator
#print axioms CriticalGrid.sparseEnvelope
#print axioms CriticalGrid.fourLogs
#print axioms CriticalGrid.realImaginary
#print axioms CriticalGrid.hsPullback
