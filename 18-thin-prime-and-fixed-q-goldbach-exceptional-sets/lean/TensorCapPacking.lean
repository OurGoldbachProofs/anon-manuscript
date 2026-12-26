import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TensorCapPacking

variable {ι κ : Type*}

/-- Euclidean expansion after phase alignment and realification. -/
theorem energy (s : Finset ι) (r : Finset κ) (v : ι → κ → ℝ) :
    (∑ k ∈ r, (∑ i ∈ s, v i k)^2) =
    ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ r, v i k * v j k := by
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  simp only [mul_comm]

/-- A finite code bound. The vector z includes the tensor weights. -/
theorem packing (s : Finset ι) (r : Finset κ) (v : ι → κ → ℝ) (z : κ → ℝ)
    (a b d : ℝ) (ha : 0 < a) (hb : 0 ≤ b)
    (hn : ∑ k ∈ r, z k ^ 2 ≤ 1)
    (hrow : ∀ i ∈ s, a ≤ ∑ k ∈ r, z k * v i k)
    (hdiag : ∀ i ∈ s, ∑ k ∈ r, v i k ^ 2 ≤ d)
    (hoff : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∑ k ∈ r, v i k * v j k ≤ b) :
    (s.card : ℝ)^2 * (a^2-b) ≤ s.card * d := by
  classical
  let m : ℝ := s.card
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hc : m*a ≤ ∑ k ∈ r, z k * (∑ i ∈ s, v i k) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simpa [m] using Finset.sum_le_sum hrow
  have hg : ∑ k ∈ r, (∑ i ∈ s, v i k)^2 ≤ m * (d + m*b) := by
    rw [energy]
    have h : ∀ i ∈ s, ∑ j ∈ s, ∑ k ∈ r, v i k * v j k ≤ d + m*b := by
      intro i hi
      calc
        _ ≤ ∑ j ∈ s, ((if i = j then d else 0) + b) := by
          apply Finset.sum_le_sum
          intro j hj
          by_cases eq : i = j
          · subst j
            simp only [ite_true, ← pow_two]
            exact (hdiag i hi).trans (le_add_of_nonneg_right hb)
          · simpa [eq] using hoff i hi j hj eq
        _ = _ := by simp [Finset.sum_add_distrib, hi, m]
    simpa [m] using Finset.sum_le_sum h
  have he : 0 ≤ ∑ k ∈ r, ((∑ i ∈ s, v i k) - (m*a)*z k)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have eq : ∀ k, ((∑ i ∈ s, v i k) - (m*a)*z k)^2 =
      (∑ i ∈ s, v i k)^2 - 2*(m*a)*(z k * ∑ i ∈ s, v i k) + (m*a)^2*z k^2 := by
    intro k
    ring
  simp only [eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at he
  change m^2 * (a^2-b) ≤ m * d
  linarith only [he, hg, mul_le_mul_of_nonneg_left hn (sq_nonneg (m*a)),
    mul_le_mul_of_nonneg_left hc (mul_nonneg hm ha.le)]

/-- Cost of the weight 1 / (t + e). -/
theorem weight_cost (t e : ℝ) (ht : 0 ≤ t) (he : 0 < e) :
    t^2 / (t+e) ≤ t := by
  apply (div_le_iff₀ (add_pos_of_nonneg_of_pos ht he)).mpr
  linarith only [mul_nonneg ht he.le]

/-- A large off-diagonal entry forces an increment unless the center is large. -/
theorem new_direction (s e b u v : ℝ) (hs : 0 ≤ s) (he : 0 < e)
    (gap : s + 3*e ≤ b) (large : b^2 < (s+e) * (s+u+v)) :
    e < u ∨ e < v := by
  by_contra! h
  have hstep := mul_le_mul_of_nonneg_left (show s+u+v ≤ s+2*e by linarith [h.1,h.2])
    (show 0 ≤ s+e by linarith)
  have hbase := mul_self_le_mul_self (show 0 ≤ s+3*e by linarith) gap
  linarith only [hstep, hbase, large, mul_nonneg hs he.le, sq_nonneg e]

end TensorCapPacking
#print axioms TensorCapPacking.energy
#print axioms TensorCapPacking.packing
#print axioms TensorCapPacking.weight_cost
#print axioms TensorCapPacking.new_direction
