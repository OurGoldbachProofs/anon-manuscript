import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace RefundGeometry

/-- Two extensions winning a full refund would force a short five-set. -/
theorem uniqueRefund (s u v total a : ℝ)
    (hu : s+2*u < total-a) (hv : s+2*v < total-a)
    (gap : s+u+v < a ∨ total-a ≤ s+u+v) :
    s+u+v < a := by rcases gap with h|h <;> linarith

theorem refundCard {ι : Type} (T : Finset ι) (x : ι → ℝ)
    (s a : ℝ) (hx : ∀ i ∈ T, s+2*x i < 2-a)
    (hy : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → 2-a ≤ s+x i+x j) :
    T.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  by_contra h
  linarith [hx i hi, hx j hj, hy i hi j hj h]

theorem signFromRefund {ι : Type} (T : Finset ι) (x : ι → ℝ)
    (s a fee : ℝ) (hf : 0 ≤ fee) (hx : ∀ i ∈ T, s+2*x i < 2-a)
    (hy : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → 2-a ≤ s+x i+x j) :
    0 ≤ (1-(T.card : ℝ))*fee := by
  have h : (T.card : ℝ) ≤ 1 := by exact_mod_cast refundCard T x s a hx hy
  exact mul_nonneg (sub_nonneg.mpr h) hf

theorem integrationPlane (s u p a : ℝ) (ht : p+s+u = 2) :
    2-a ≤ s+2*u ↔ 0 ≤ u-p+a := by constructor <;> intro h <;> linarith

theorem boxInterior (b u A : ℝ) (hu : u < 1)
    (h : b+5 ≤ A) : b+5*u < A := by linarith

theorem productMajorant (x y t v : ℝ) (ht : t=x+y)
    (ha : y ≤ v) (hb : 2*v ≤ t) :
    x*y ≤ (t-v)*v := by
  nlinarith only [congrArg (fun z : ℝ => z*y) ht,
    mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ t-v-y by linarith)]

theorem fourPointPrice (a b c d e f u v w t : ℝ) :
    (a+b+c)+(a+d+e)+(b+d+f)+(c+e+f)-(a+b+c+d+e+f)
      + u+v+w+t = a+b+c+d+e+f+(u+v+w+t) := by ring

theorem strictWidth :
    (910640:ℚ)/1000000 - 274/301 < 1/2500 := by norm_num

end RefundGeometry

#print axioms RefundGeometry.uniqueRefund
#print axioms RefundGeometry.refundCard
#print axioms RefundGeometry.signFromRefund
#print axioms RefundGeometry.integrationPlane
#print axioms RefundGeometry.boxInterior
#print axioms RefundGeometry.productMajorant
#print axioms RefundGeometry.fourPointPrice
#print axioms RefundGeometry.strictWidth
