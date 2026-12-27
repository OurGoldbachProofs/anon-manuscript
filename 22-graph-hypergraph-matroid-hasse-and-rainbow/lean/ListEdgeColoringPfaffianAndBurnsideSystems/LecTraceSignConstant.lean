import ListEdgeColoringPfaffianAndBurnsideSystems.LecTraceSignTotal
import ListEdgeColoringPfaffianAndBurnsideSystems.LecClassSide
import Mathlib.GroupTheory.Perm.Cycle.Type

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Layers


variable {p : ℕ} [Fact p.Prime]

theorem layer_swap_sign (ho : Odd p) :
    Equiv.Perm.sign (Equiv.sumComm (F p) (F p)) = -1 := by
  let σ : Equiv.Perm (V p) := Equiv.sumComm (F p) (F p)
  have h₂ : σ ^ 2 = 1 := by
    rw [pow_two]
    apply Equiv.ext
    rintro (a|a) <;> rfl
  have h₀ : Fintype.card (Function.fixedPoints σ) = 0 := by
    apply Fintype.card_eq_zero_iff.mpr
    refine ⟨?_⟩
    rintro ⟨a,h⟩
    rw [Function.mem_fixedPoints_iff] at h
    cases a <;> cases h
  change Equiv.Perm.sign σ = -1
  rw [Equiv.Perm.sign_of_pow_two_eq_one h₂, h₀, Fintype.card_sum, ZMod.card, Nat.sub_zero,
    ← two_mul, Nat.mul_div_cancel_left _ (by decide), ho.neg_one_pow]

theorem layer_neg_sign (ho : Odd p) :
    Equiv.Perm.sign (Equiv.neg (F p)) = (-1) ^ ((p - 1) / 2) := by
  let σ : Equiv.Perm (F p) := Equiv.neg (F p)
  have h₂ : σ ^ 2 = 1 := by
    rw [pow_two]
    exact Equiv.ext fun x => neg_neg x
  have h₁ : Fintype.card (Function.fixedPoints σ) = 1 := by
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨⟨0,neg_zero⟩, fun x => Subtype.ext ?_⟩
    exact no_opposite ho x.property
  change Equiv.Perm.sign σ = _
  rw [Equiv.Perm.sign_of_pow_two_eq_one h₂, h₁, ZMod.card]

theorem reverseLayers_sign (ho : Odd p) :
    Equiv.Perm.sign (reverseLayers p) = (-1) ^ ((p - 1) / 2 + 1) := by
  rw [reverseLayers, Equiv.Perm.sign_trans, Equiv.Perm.sign_sumCongr,
    Equiv.Perm.sign_refl, one_mul, layer_swap_sign ho, layer_neg_sign ho, pow_succ]

end Lec.Layers

