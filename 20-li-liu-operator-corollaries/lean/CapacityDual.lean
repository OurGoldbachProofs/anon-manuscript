import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CapacityDual

theorem dualBound {ι κ : Type} (I : Finset ι) (K : Finset κ)
    (A : ι → κ → ℝ) (price limit : κ → ℝ) (need mass : ι → ℝ)
    (hp : ∀ j ∈ K, 0 ≤ price j)
    (hm : ∀ i ∈ I, 0 ≤ mass i)
    (cover : ∀ i ∈ I, need i ≤ ∑ j ∈ K, A i j * price j)
    (pack : ∀ j ∈ K, ∑ i ∈ I, mass i * A i j ≤ limit j) :
    ∑ i ∈ I, mass i * need i ≤ ∑ j ∈ K, limit j * price j := by
  calc
    _ ≤ ∑ i ∈ I, mass i * ∑ j ∈ K, A i j * price j := by
      exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (cover i hi) (hm i hi)
    _ = ∑ j ∈ K, (∑ i ∈ I, mass i * A i j) * price j := by
      simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (pack j hj) (hp j hj)

theorem trim (m c : ℝ) (hm : 0 < m) (hc : 0 ≤ c) :
    0 ≤ min 1 (c/m) ∧ min 1 (c/m)*m ≤ c ∧
    m*(1-min 1 (c/m)) = max 0 (m-c) := by
  have h : min 1 (c/m)*m = min m c := by
    rw [min_mul_of_nonneg _ _ hm.le, one_mul, div_mul_cancel₀ _ hm.ne']
  refine ⟨le_min zero_le_one (div_nonneg hc hm.le), h.le.trans (min_le_right _ _), ?_⟩
  rw [mul_sub, mul_one, mul_comm m, h]
  rcases le_total m c with e | e
  · rw [min_eq_left e, max_eq_left (sub_nonpos.mpr e), sub_self]
  · rw [min_eq_right e, max_eq_right (sub_nonneg.mpr e)]

theorem fiveLeaves (d a b c e : ℝ) :
    d + a - (4*a-b) + (6*a-3*b+c) - (4*a-3*b+2*c-e) =
      d-a+b-c+e := by ring

theorem fourLeaves (d a b c : ℝ) :
    2+d+a-(3*a-b)+(3*a-2*b+c) = 2+d+a-b+c := by ring

theorem transfer (d a b c e : ℝ) (ha : 0 ≤ a)
    (h : 0 ≤ d-a+b-c+e) : c ≤ d+b+e := by linarith

theorem shortFaces (z a t u v w y : ℝ) (h : a+z+t = u+v+w+y)
    (hy : z+t < y) : u+v+w < a := by linarith

theorem fourthBudget (a z t v : ℝ) (ha : 0 ≤ a) (hz : 0 < z)
    (ht : 0 ≤ t) (hv : z+t < v) : z*(a-t+v) ≤ v*(a+z) := by nlinarith

theorem geometricMinorant (x : ℝ) :
    x*(1+(1-x)+(1-x)^2+(1-x)^3+(1-x)^4+(1-x)^5) ≤ 1 := by
  have h : 0 ≤ (1-x)^6 := by positivity
  linarith only [h]

end CapacityDual
#print axioms CapacityDual.dualBound
#print axioms CapacityDual.trim
#print axioms CapacityDual.fiveLeaves
#print axioms CapacityDual.fourLeaves
#print axioms CapacityDual.transfer
#print axioms CapacityDual.shortFaces
#print axioms CapacityDual.fourthBudget
#print axioms CapacityDual.geometricMinorant
