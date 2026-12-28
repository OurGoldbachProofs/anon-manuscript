import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {G H : Type*} [CommGroup G] [Group H]

theorem liftPower (φ : G →* H) (hs : Function.Surjective φ) (n : ℕ)
    (hc : (Nat.card φ.ker).Coprime n) {x : G} {y : H} (e : y ^ n = φ x) :
    ∃ z : G, z ^ n = x := by
  obtain ⟨b,rfl⟩ := hs y
  have h : x / b ^ n ∈ φ.ker := by
    rw [MonoidHom.mem_ker, map_div, map_pow, e, div_eq_mul_inv, mul_inv_cancel]
  obtain ⟨a,ha⟩ := (powCoprime hc).surjective ⟨x / b ^ n,h⟩
  rw [powCoprime_apply] at ha
  refine ⟨a.val * b,?_⟩
  rw [mul_pow, ← Subgroup.coe_pow, ha]
  exact div_mul_cancel _ _

end MalleConjectureAndStackyTamagawaSystems
