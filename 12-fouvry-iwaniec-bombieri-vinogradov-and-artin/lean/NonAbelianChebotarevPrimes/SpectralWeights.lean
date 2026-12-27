import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NonAbelianChebotarevPrimes.SpectralWeights

theorem columnCost {α : Type} (s : Finset α) (d a : α → ℝ) (g c : ℝ)
    (regular : ∑ i ∈ s, d i ^ 2 = g) (column : ∑ i ∈ s, a i ^ 2 = g/c) :
    (∑ i ∈ s, d i * a i)^2 ≤ g^2/c := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s d a
  rw [regular, column, ← mul_div_assoc, ← sq] at h
  exact h

theorem absoluteCost (c g T : ℝ) (hc : 0 < c) (hg : 0 < g)
    (hcst : T^2 ≤ g^2/c) : (c/g*T)^2 ≤ c := by
  rw [mul_pow]
  calc
    _ ≤ (c/g)^2 * (g^2/c) := mul_le_mul_of_nonneg_left hcst (sq_nonneg _)
    _ = c := by field_simp

theorem fullConductor {α : Type} (s : Finset α) (d a q : α → ℝ)
    (hq : ∀ i ∈ s, 0 ≤ q i) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hd : ∀ i ∈ s, 1 ≤ d i) (tr : ∀ i ∈ s, a i ≤ d i) :
    (∑ i ∈ s, a i * q i) ≤ ∑ i ∈ s, d i * q i ∧
    (∑ i ∈ s, a i * q i) ≤ ∑ i ∈ s, d i * a i * q i := by
  constructor
  · exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (tr i hi) (hq i hi))
  · exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (ha i hi) (hd i hi)) (hq i hi))

theorem reversedInduction {α β : Type} (s : Finset α) (r : Finset β)
    (cost full : α → ℝ) (b : β → ℝ) (m : α → β → ℝ)
    (hc : ∀ i ∈ s, 0 ≤ cost i)
    (hg : ∀ i ∈ s, full i ≤ ∑ j ∈ r, m i j * b j) :
    ∑ i ∈ s, full i * cost i ≤
      ∑ j ∈ r, b j * (∑ i ∈ s, m i j * cost i) := by
  calc
    _ ≤ ∑ i ∈ s, (∑ j ∈ r, m i j * b j) * cost i :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hg i hi) (hc i hi)
    _ = _ := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem exceptionBudget {α : Type} (s : Finset α) (x : ℝ) (r : α → ℝ)
    (hx : 0 < x) (low : ∀ i ∈ s, x ≤ |r i|) (B : ℝ)
    (energy : ∑ i ∈ s, (r i)^2 ≤ B) : (s.card : ℝ) ≤ B/x^2 := by
  apply (le_div_iff₀ (by positivity : 0 < x^2)).mpr
  calc
    _ = ∑ _i ∈ s, x^2 := by simp
    _ ≤ ∑ i ∈ s, (r i)^2 := Finset.sum_le_sum fun i hi => by
      simpa using pow_le_pow_left₀ hx.le (low i hi) 2
    _ ≤ B := energy

theorem threeTermExpansion (x y z X Y Z : ℝ) :
    x*y*z-X*Y*Z = (x-X)*y*z + X*(y-Y)*z + X*Y*(z-Z) := by ring

end NonAbelianChebotarevPrimes.SpectralWeights
