import MalleConjectureAndStackyTamagawaSystems.MstPermRegular
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {α : Type*} [AddGroup α]

/-- Regular action by translations, viewed as a subgroup of the symmetric group. -/
def translationGroup (α : Type*) [AddGroup α] : Subgroup (Equiv.Perm α) where
  carrier := {g | ∃ a : α, Equiv.addLeft a = g}
  one_mem' := ⟨0, Equiv.Perm.ext fun x => zero_add x⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, Equiv.Perm.ext fun x => add_assoc a b x⟩
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨-a, Equiv.Perm.ext fun _ => rfl⟩

theorem translation_mem (a : α) : Equiv.addLeft a ∈ translationGroup α := ⟨a, rfl⟩

theorem translation_injective : Function.Injective (Equiv.addLeft : α → Equiv.Perm α) := by
  intro a b e
  have h : a + 0 = b + 0 := congrArg (fun k : Equiv.Perm α => k 0) e
  exact add_right_cancel h

theorem translation_eq_one_iff (a : α) : Equiv.addLeft a = 1 ↔ a = 0 := by
  have h : Equiv.addLeft (0 : α) = 1 := Equiv.Perm.ext fun x => zero_add x
  rw [← h, translation_injective.eq_iff]

theorem translation_card (α : Type*) [AddGroup α] :
    Nat.card (translationGroup α) = Nat.card α := by
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective (fun x => ⟨Equiv.addLeft x, translation_mem x⟩) ⟨?_, ?_⟩
  · exact fun _ _ h => translation_injective (congrArg Subtype.val h)
  · rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩

theorem translation_order_ge_two [Finite α] {a : α} (ha : a ≠ 0) : 2 ≤ addOrderOf a := by
  have hne : addOrderOf a ≠ 1 := by
    intro he
    have h := addOrderOf_nsmul_eq_zero a
    rw [he, one_nsmul] at h
    exact ha h
  have := addOrderOf_pos a
  omega

theorem translation_minFac_bound [Fintype α] {a : α} (ha : a ≠ 0) :
    (Fintype.card α).minFac ≤ addOrderOf a := by
  apply Nat.minFac_le_of_dvd (translation_order_ge_two ha)
  simpa only [Nat.card_eq_fintype_card] using addOrderOf_dvd_natCard a

end MalleConjectureAndStackyTamagawaSystems
