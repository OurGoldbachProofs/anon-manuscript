import NoetherCalogeroMoserAndBrauerObstructions.NcmFWeight
import NoetherCalogeroMoserAndBrauerObstructions.NcmCCoeffRotation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Cyclic

noncomputable section

variable (L : Type*) [Field L] [Algebra ℚ L] [IsCyclotomicExtension {8} ℚ L]

theorem semi_action (g : (ZMod 8)ˣ) {x : RationalField L 8} (hx : Semi L x) :
    Semi L (coeffAct L (γ L g) x) := by
  obtain ⟨h, a, ha⟩ := hx
  refine ⟨(map_ne_zero_iff _ (coeffAct L (γ L g)).injective).mpr h, γ L g a, ?_⟩
  rw [rotateCoefficients, ha, map_mul, coeffAct_scalar]

theorem weight_action (g : (ZMod 8)ˣ) {x : RationalField L 8} (hx : Semi L x) :
    weight L (coeffAct L (γ L g) x) = g.val * weight L x := by
  apply weight_unique L (semi_action L g hx).1
  rw [rotateCoefficients, weight_spec L hx, map_mul, coeffAct_scalar, gamma_eigenvalue]

theorem weight_inv {x : RationalField L 8} (hx : Semi L x) :
    weight L x⁻¹ = -weight L x := by
  have hi : Semi L x⁻¹ := by
    obtain ⟨h, a, ha⟩ := hx
    exact ⟨inv_ne_zero h, a⁻¹, by rw [map_inv₀, ha, mul_inv, map_inv₀]⟩
  apply eq_neg_of_add_eq_zero_left
  rw [← weight_mul L hi hx]
  exact (weight_zero_iff L (semi_mul L hi hx)).mpr
    (by rw [inv_mul_cancel₀ hx.1]; exact one_mem _)

end

end NoetherCalogeroMoserAndBrauerObstructions.Cyclic
