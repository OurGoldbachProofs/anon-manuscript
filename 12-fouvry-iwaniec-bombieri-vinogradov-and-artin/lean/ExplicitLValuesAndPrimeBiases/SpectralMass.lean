import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExplicitLValuesAndPrimeBiases.SpectralMass

noncomputable def poisson (a t : ℝ) : ℝ := a / (a ^ 2 + t ^ 2)

theorem poleComparison (t : ℝ) :
    1 / (1 / 4 + t ^ 2) ≤ 4 * poisson 1 t := by
  unfold poisson
  field_simp
  nlinarith only [sq_nonneg t]

theorem hadamardBound {ι : Type} (s : Finset ι) (t m : ι → ℝ)
    (hm : ∀ i ∈ s, 0 ≤ m i) (b : ℝ)
    (h : (∑ i ∈ s, m i * poisson 1 (t i)) ≤ b) :
    (∑ i ∈ s, m i * (1 / (1 / 4 + t i ^ 2))) ≤ 4 * b := by
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 4))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (poleComparison _) (hm i hi)

theorem collisionCost {ι : Type} (s : Finset ι) (w m : ι → ℝ) :
    (∑ i ∈ s, w i * m i) ^ 2 ≤ (∑ i ∈ s, w i ^ 2) * ∑ i ∈ s, m i ^ 2 :=
  Finset.sum_mul_sq_le_sq_mul_sq s w m

theorem boundedCoincidence {ι : Type} (s : Finset ι) (w m : ι → ℝ) (B : ℝ)
    (hm : ∀ i ∈ s, 0 ≤ m i) (h : ∑ i ∈ s, m i ≤ B) :
    (∑ i ∈ s, w i * m i) ^ 2 ≤ B * ∑ i ∈ s, w i ^ 2 * m i := by
  have hf : ∀ i ∈ s, 0 ≤ w i ^ 2 * m i :=
    fun i hi => mul_nonneg (sq_nonneg _) (hm i hi)
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s hm hf
    (r := fun i => w i * m i) (fun i _ => le_of_eq (by ring))
  exact hcs.trans (mul_le_mul_of_nonneg_right h (Finset.sum_nonneg hf))

theorem pairedCost (m t a : ℝ) (hm : 0 ≤ m)
    (localMass : m * (1 + 1 / (1 + 4 * t ^ 2)) ≤ a) :
    m ^ 2 / (1 / 4 + t ^ 2) ≤ 2 * m * a / (1 + t ^ 2) := by
  have ha : 0 ≤ a := (show 0 ≤ m * (1 + 1 / (1 + 4 * t ^ 2)) by positivity).trans localMass
  have h := mul_le_mul_of_nonneg_left localMass hm
  field_simp at h ⊢
  nlinarith only [h, mul_nonneg (mul_nonneg hm ha) (sq_nonneg t),
    mul_nonneg (sq_nonneg m) (sq_nonneg t)]

theorem varianceTransfer {ι : Type} (s : Finset ι) (m t l : ι → ℝ) (a b c : ℝ)
    (ha : 0 ≤ a) (hm : ∀ i ∈ s, 0 ≤ m i)
    (localMass : ∀ i ∈ s, m i * (1 + 1 / (1 + 4 * t i ^ 2)) ≤ a + l i)
    (h : ∑ i ∈ s, m i / (1 + t i ^ 2) ≤ b)
    (hl : ∑ i ∈ s, m i * l i / (1 + t i ^ 2) ≤ c) :
    ∑ i ∈ s, m i ^ 2 / (1 / 4 + t i ^ 2) ≤ 2 * (a * b + c) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left h ha) hl) (by norm_num : (0 : ℝ) ≤ 2))
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  exact (pairedCost _ _ _ (hm i hi) (localMass i hi)).trans (le_of_eq (by ring))

theorem excess (a s : ℝ) (ha : 0 < a) (hs : 0 ≤ s) (h : s ≤ a) :
    s ^ 2 / a ≤ s := by
  rw [div_le_iff₀ ha, sq]
  exact mul_le_mul_of_nonneg_left h hs

end ExplicitLValuesAndPrimeBiases.SpectralMass
