import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DoubleCompletion

theorem centered (U P Q : ℝ) :
    (U - P)*(U - Q) = U*U - P*U - Q*U + P*Q := by ring

theorem crtDifference (h h' u u' w : ℤ) (hw : w = h*u' - h'*u)
    (m t : ℤ) (hm : m*u*u' ≡ 1 [ZMOD t]) :
    w*m ≡ h*(m*u') - h'*(m*u) [ZMOD t] ∧
    w*m*u*u' ≡ w [ZMOD t] := by
  constructor
  · rw [hw, show (h*u'-h'*u)*m = h*(m*u') - h'*(m*u) by ring]
  · simpa only [mul_one, mul_assoc] using hm.mul_left w

theorem secondVariable (n j d x y : ℝ) :
    n*x+(n+d*j)*y = n*(x+y)+j*(d*y) := by ring

theorem completeWindow {ι κ : Type} (s : Finset ι) (t : Finset κ)
    (f : ι → κ → ℝ) (v : κ → ℝ) (A B : ℝ)
    (ha : 0 ≤ A) (h : ∀ j ∈ t, (∑ i ∈ s, f i j) ≤ A*v j)
    (hv : (∑ j ∈ t, v j) ≤ B) :
    (∑ j ∈ t, ∑ i ∈ s, f i j) ≤ A*B := by
  exact (Finset.sum_le_sum h).trans (by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hv ha)

theorem squarefreeOverlap (a b g : ℝ) (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) :
    a*b/g * (g/(a*b)) = 1 := by field_simp

theorem averagedFactor {ι : Type} (s : Finset ι) (f : ι → ℝ) (B : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ f i) (h : ∑ i ∈ s, f i ≤ B) :
    (∑ i ∈ s, ∑ j ∈ s, f i*f j) ≤ B^2 := by
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [← sq]
  exact pow_le_pow_left₀ (Finset.sum_nonneg hp) h 2

theorem overlapDiagonal (b l r : ℝ)
    (h : b < l) (g : l ≤ r) :
    b - l < 0 ∧ b-r < 0 ∧ -r + b < 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem frequencyRange (r b : ℝ) (hr : r ≤ 713/10000)
    (hb : b ≤ 1/10000) :
    2*(r+b)+(r+b)-(1/2-r)/2 ≤ -3/20000 ∧
    2*b+2*r-(1/2-r)/2 ≤ -7/100 := by constructor <;> linarith

theorem limitExponent (r : ℝ) :
    2*r+r-(1/2-r)/2 < 0 ↔ r < 1/14 := by constructor <;> intro <;> linarith

theorem rectangleArea (c j t : ℝ) (hj : j*t^2=c) :
    j*t^2 = c ∧ j*(t*t*t) = c*t := by
  exact ⟨hj, by rw [← hj]; ring⟩

theorem convolutionTail {ι : Type} (s : Finset ι) (key : ι → ℕ)
    (W : ι → ℝ) (h : ∀ i ∈ s, key i ≠ 1)
    (u : ℕ → ℝ) (hu : ∀ m, m ≠ 1 → u m = 0) :
    (∑ i ∈ s, W i*u (key i)) = 0 := by
  exact Finset.sum_eq_zero fun i hi => by rw [hu _ (h i hi), mul_zero]

end DoubleCompletion

#print axioms DoubleCompletion.centered
#print axioms DoubleCompletion.crtDifference
#print axioms DoubleCompletion.secondVariable
#print axioms DoubleCompletion.completeWindow
#print axioms DoubleCompletion.squarefreeOverlap
#print axioms DoubleCompletion.averagedFactor
#print axioms DoubleCompletion.overlapDiagonal
#print axioms DoubleCompletion.frequencyRange
#print axioms DoubleCompletion.limitExponent
#print axioms DoubleCompletion.rectangleArea
#print axioms DoubleCompletion.convolutionTail
