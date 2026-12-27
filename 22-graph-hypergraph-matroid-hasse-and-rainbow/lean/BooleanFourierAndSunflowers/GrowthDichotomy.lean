module
public import BooleanFourierAndSunflowers.GrowthRays
public import BooleanFourierAndSunflowers.GrowthProgressions

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BooleanFourierAndSunflowers.Growth
open Finset
open scoped Pointwise

theorem ap_product (n : ℕ) :
    n ^ 4 ≤ 8 * (Nat.log 2 n + 1) * (2 * n - 1) ^ 2 * #(ap n * ap n) := by
  let f : ℕ →+* ℝ := Nat.castRingHom ℝ
  have hf : Function.Injective f := Nat.cast_injective
  have hp : ∀ a ∈ (ap n).image f, 0 < a := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    have hx' : 0 < x := (mem_Icc.mp hx).1
    exact Nat.cast_pos.mpr hx'
  have h := solymosi_positive hp
  rw [← Finset.image_add f, ← Finset.image_mul f] at h
  simpa only [card_image_of_injective _ hf, card_ap, ap_sum] using h

theorem ap_product_log (n : ℕ) (hn : 0 < n) :
    n ^ 2 ≤ 32 * (Nat.log 2 n + 1) * #(ap n * ap n) := by
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < n ^ 2)
  rw [← pow_add]
  refine (ap_product n).trans ?_
  calc
    _ ≤ 8 * (Nat.log 2 n + 1) * (2 * n) ^ 2 * #(ap n * ap n) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le ..) 2))
    _ = _ := by ring

theorem dichotomy (n : ℕ) (hn : 0 < n) :
    #(ap n + ap n) = 2 * n - 1 ∧ n ^ 2 ≤ 32 * (Nat.log 2 n + 1) * #(ap n * ap n) ∧
    #(gp n * gp n) = 2 * n - 1 ∧ #(gp n + gp n) = n * (n + 1) / 2 :=
  ⟨ap_sum n, ap_product_log n hn, gp_product n, gp_sum n⟩

end BooleanFourierAndSunflowers.Growth
