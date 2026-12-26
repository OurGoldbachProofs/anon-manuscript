import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MonotoneCharges

/-- The normalized number of long arcs increases with arc length. -/
theorem arcGrowth (f g j : ℕ) (h : f ≤ j) (hn : f ≠ 0 → f+1 ≤ g) :
    f*(j+1) ≤ g*j := by
  by_cases hf : f = 0
  · simp [hf]
  · have ht := Nat.mul_le_mul_right j (hn hf)
    nlinarith only [ht,h]

theorem weightedSteps {ι : Type} (t : Finset ι) (p v : ι → ℝ) (L U : ℝ)
    (hp : ∀ i ∈ t, 0 ≤ p i) (mass : ∑ i ∈ t, p i = 1)
    (hv : ∀ i ∈ t, L ≤ v i ∧ v i ≤ U) :
    L ≤ ∑ i ∈ t, p i * v i ∧ ∑ i ∈ t, p i * v i ≤ U := by
  have aux (x : ℝ) : ∑ i ∈ t, p i * x = x := by rw [← Finset.sum_mul, mass, one_mul]
  constructor
  · calc
      L = ∑ i ∈ t, p i * L := (aux _).symm
      _ ≤ _ := Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (hv i hi).1 (hp i hi)
  · calc
      _ ≤ ∑ i ∈ t, p i * U := Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (hv i hi).2 (hp i hi)
      _ = U := aux _

theorem forcedPrice {ι : Type} (t : Finset ι) (w d : ι → ℝ) (s p : ℝ)
    (hw : ∀ i ∈ t, 0 ≤ w i) (hd : ∀ i ∈ t, 0 ≤ p+d i)
    (h : ∑ i ∈ t, w i = (s-1)/2)
    (ha : p+1 = (s+1)/2+∑ i ∈ t, w i*d i) :
    s-1 ≤ (s+1)*p := by
  have hb : 0 ≤ ∑ i ∈ t, w i*(p+d i) :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (hd i hi)
  simp_rw [mul_add] at hb
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, h] at hb
  linarith

theorem centeredLabels (p : ℝ) :
    (p-1)^2+2*(p-1)*(1-p/2)+(1-p) = 0 := by ring

theorem twoLegVariance (p : ℝ) :
    (p-1)^2+2*(p-1)*(1-p/2)^2+(1-p)^2 = p^2*(p-1)/2 := by ring

theorem eulerTail (n : ℝ) (hn : 1 < n) :
    (n-1)/n/(1-1/n^2) = n/(n+1) := by
  have h1 : n ≠ 0 := by linarith
  have h2 : n^2-1 ≠ 0 := by nlinarith
  have h3 : n+1 ≠ 0 := by linarith
  have h4 : 1-1/n^2 ≠ 0 := by
    apply sub_ne_zero.mpr
    rw [ne_eq, eq_div_iff (by positivity : n^2 ≠ 0)]
    intro h
    apply h2
    linarith
  field_simp
  ring

theorem pairedPilot :
    (63891819:ℚ)/100000000 < 1 - 4*(1/100)*1001/(1000*(333/1000)^2) := by
  norm_num

end MonotoneCharges

#print axioms MonotoneCharges.arcGrowth
#print axioms MonotoneCharges.weightedSteps
#print axioms MonotoneCharges.forcedPrice
#print axioms MonotoneCharges.centeredLabels
#print axioms MonotoneCharges.twoLegVariance
#print axioms MonotoneCharges.eulerTail
#print axioms MonotoneCharges.pairedPilot
