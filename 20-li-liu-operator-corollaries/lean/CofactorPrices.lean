import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CofactorPrices

def den (h : ℝ) := h*(h+1)-6

noncomputable def fee (h k : ℝ) := den h*(k-1) - (4*h-8)*k*(k-1)/2 + k*(k-1)*(k-2)

theorem admissible (h : ℝ) (hh : 9 ≤ h) : 3*(4*h-8) ≤ den h ∧ 6 < den h := by
  unfold den
  constructor <;> nlinarith

theorem adjacent (k h : ℤ) : 0 ≤ (k-h)*(k-h-1) := by
  rcases le_or_gt k h with h₁ | h₁
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact mul_nonneg (by omega) (by omega)

theorem lowerFactor (h k : ℝ) :
    den h*(k-1)-(4*h-8)*k*(k-1)/2+(k-1)*(k-2)*(k-3) =
      (k-1)*(k-h)*(k-h-1) := by
  unfold den
  ring

theorem nonnegativeLoss (h k : ℤ) (p q : ℝ) (hh : 9 ≤ h) (hk : 6 ≤ k)
    (hp : 2*p ≤ (k:ℝ)*(k-1)) (hq : ((k:ℝ)-1)*(k-2)*(k-3) ≤ 6*q) :
    0 ≤ den h*(k-1)-(4*h-8)*p+6*q := by
  have h₁ : (9:ℝ) ≤ h := by exact_mod_cast hh
  have h₂ : (6:ℝ) ≤ k := by exact_mod_cast hk
  have hz : 0 ≤ ((k:ℝ)-h)*(k-h-1) := by exact_mod_cast adjacent k h
  have ha := mul_nonneg (show (0:ℝ) ≤ k-1 by linarith) hz
  rw [← mul_assoc, ← lowerFactor] at ha
  linarith only [ha, hq, mul_le_mul_of_nonneg_left hp (show (0:ℝ) ≤ 4*h-8 by linarith)]

noncomputable def envelope (h k r : ℝ) :=
  fee h k + (4*h-8)*r - 3*((k-1)*(k-2)-(k-1-r)*(k-2-r))

theorem starIdentity (h k r : ℝ) :
    (k-1)*envelope h k r =
    (k-1-r)*fee h k + r*(den h+fee h (k-1)) - 3*r*(k-1-r)*(k-1) := by
  unfold envelope fee den
  ring

theorem upperBound (h k r : ℝ) (hk : 1 < k) (hr : 0 ≤ r) (ht : r ≤ k-1) :
    envelope h k r ≤ max (fee h k) (den h+fee h (k-1)) := by
  apply le_of_mul_le_mul_left _ (show 0 < k-1 by linarith)
  rw [starIdentity]
  have hu := mul_le_mul_of_nonneg_left (le_max_left (fee h k) (den h+fee h (k-1)))
    (show 0 ≤ k-1-r by linarith)
  have hv := mul_le_mul_of_nonneg_left (le_max_right (fee h k) (den h+fee h (k-1))) hr
  have hz := mul_nonneg (mul_nonneg hr (sub_nonneg.mpr ht)) (sub_nonneg.mpr hk.le)
  linarith only [hu, hv, hz]

theorem triangle (k : ℝ) :
    (k-1)*(k-2)/2 - (k-4)*(k-5)/2 ≤ 3*(k-2)-2 := by linarith

theorem sixth (h p q r : ℝ) (hh : 9 ≤ h) (hp : p ≤ 15) (hq : 10-r ≤ q) :
    -5*den h+(4*h-8)*p-6*q ≤ 6*r := by
  have ha := (admissible h hh).1
  linarith only [ha, hq, mul_le_mul_of_nonneg_left hp (show 0 ≤ 4*h-8 by linarith)]

theorem scalePrice (k h : ℝ) :
    fee h k = (k-1)*(k-h)*(k-h-1) + 3*(k-1)*(k-2) := by
  unfold fee den
  ring

theorem fourthTail {ι : Type} (s : Finset ι) (v w : ι → ℝ) (t : ℝ)
    (ht : 2 ≤ t) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (t-2)^4 * (∑ i ∈ s with t ≤ v i, w i) ≤ ∑ i ∈ s, w i*(v i-2)^4 := by
  rw [Finset.mul_sum]
  refine le_trans (b := ∑ i ∈ s with t ≤ v i, w i*(v i-2)^4) ?_ ?_
  · refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hi
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sub_nonneg.mpr ht) (sub_le_sub_right hb 2) 4) (hw i ha)
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i hi _ => mul_nonneg (hw i hi) (by positivity))

end CofactorPrices

#print axioms CofactorPrices.admissible
#print axioms CofactorPrices.adjacent
#print axioms CofactorPrices.lowerFactor
#print axioms CofactorPrices.nonnegativeLoss
#print axioms CofactorPrices.starIdentity
#print axioms CofactorPrices.upperBound
#print axioms CofactorPrices.triangle
#print axioms CofactorPrices.sixth
#print axioms CofactorPrices.scalePrice
#print axioms CofactorPrices.fourthTail
