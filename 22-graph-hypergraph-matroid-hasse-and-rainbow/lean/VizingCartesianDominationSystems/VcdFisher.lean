import VizingCartesianDominationSystems.VcdStrongDual
import VizingCartesianDominationSystems.VcdDualTensor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)

theorem fractional_vizing :
    fractional G * fractional H ≤ fractional (G.boxProd H) := by
  obtain ⟨u,hu,he⟩ := dual_optimum G
  obtain ⟨v,hv,hf⟩ := dual_optimum H
  rw [← he,← hf]
  exact tensor_estimate G H hu hv

theorem mixed_fisher :
    (gamma G : ℝ) * fractional H ≤ gamma (G.boxProd H) := by
  obtain ⟨D,hd,he⟩ := minimumSet (G.boxProd H)
  obtain ⟨v,hv,hf⟩ := dual_optimum H
  rw [← hd,← hf]
  let b := fun y => (loadAt (flipSet D) y : ℝ)
  have hi (y : W) : (gamma G : ℝ) ≤ ∑ t ∈ ball H y, b t := by
    unfold b
    rw [← Nat.cast_sum]
    exact_mod_cast layer he y
  calc
    _ ≤ ∑ y, v y * ∑ t ∈ ball H y, b t := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun y _ => by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hi y) (hv.1 y)
    _ = _ := swap_real H v b
    _ ≤ ∑ y, b y := Finset.sum_le_sum fun y _ =>
      mul_le_of_le_one_right (Nat.cast_nonneg _) (hv.2 y)
    _ = _ := by unfold b; rw [← Nat.cast_sum,total_load,flip_card]

theorem fractional_exact (he : fractional H = (gamma H : ℝ)) :
    gamma G * gamma H ≤ gamma (G.boxProd H) := by
  have hi := mixed_fisher G H
  rw [he] at hi
  exact_mod_cast hi

end VizingCartesianDominationSystems
