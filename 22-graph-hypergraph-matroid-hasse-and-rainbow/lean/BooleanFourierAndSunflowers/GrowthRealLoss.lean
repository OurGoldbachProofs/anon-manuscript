module
public import BooleanFourierAndSunflowers.GrowthPopular
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BooleanFourierAndSunflowers.Growth
open Finset
open scoped Pointwise

variable {G : Type*} [DecidableEq G] [AddCommGroup G]

theorem energy_upper (A : Finset G) : A.addEnergy A ≤ #A ^ 3 := by
  let t := fun s => #(fiber A (fun p => p.1 + p.2) s)
  rw [addEnergy_eq_sum_sq']
  calc
    _ ≤ ∑ s ∈ A + A, #A * t s := sum_le_sum fun s _ => by
      rw [sq]
      exact Nat.mul_le_mul_right _ (fiber_card A s)
    _ = #A ^ 3 := by
      unfold t fiber
      rw [← mul_sum, sum_card_fiberwise_eq_card_filter, filter_eq_self.mpr, card_product]
      · ring
      · exact fun _ hx => add_mem_add (mem_product.mp hx).1 (mem_product.mp hx).2

theorem bsg_real (A : Finset G) {K : ℝ} (hk : 0 < K)
    (he : (#A : ℝ) ^ 3 / K ≤ A.addEnergy A) :
    ∃ D ⊆ A, (#A : ℝ) / (16 * K) ≤ #D ∧ (#(D + D) : ℝ) ≤ 2 ^ 64 * K ^ 20 * #A := by
  rcases A.eq_empty_or_nonempty with rfl | hn
  · exact ⟨∅, by simp⟩
  have he' : (#A : ℝ) ^ 3 ≤ K * A.addEnergy A := by
    rw [mul_comm]
    exact (div_le_iff₀ hk).mp he
  have hk1 : 1 ≤ K := by
    apply le_of_mul_le_mul_right _ (show (0 : ℝ) < (#A : ℝ) ^ 3 by positivity)
    rw [one_mul]
    exact he'.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast energy_upper A) hk.le)
  have hl : #A ^ 3 ≤ ⌈K⌉₊ * A.addEnergy A := by
    exact_mod_cast he'.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil K)
      (Nat.cast_nonneg (A.addEnergy A)))
  have hu : (⌈K⌉₊ : ℝ) ≤ 2 * K := by linarith only [Nat.ceil_lt_add_one hk.le, hk1]
  obtain ⟨D, hd, hs, hc⟩ := bsg A (Nat.ceil_pos.mpr hk) hl
  refine ⟨D, hd, (div_le_iff₀ (by positivity)).mpr ?_, ?_⟩
  · have hs' : (#A : ℝ) ≤ 8 * (⌈K⌉₊ : ℝ) * #D := by exact_mod_cast hs
    rw [mul_comm (#D : ℝ)]
    exact hs'.trans (mul_le_mul_of_nonneg_right (by linarith only [hu]) (Nat.cast_nonneg _))
  · have hc' : (#(D + D) : ℝ) ≤ 2 ^ 44 * (⌈K⌉₊ : ℝ) ^ 20 * #A := by exact_mod_cast hc
    refine hc'.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    calc
      _ ≤ (2 : ℝ) ^ 44 * (2 * K) ^ 20 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 20) (by positivity)
      _ = _ := by ring

end BooleanFourierAndSunflowers.Growth
