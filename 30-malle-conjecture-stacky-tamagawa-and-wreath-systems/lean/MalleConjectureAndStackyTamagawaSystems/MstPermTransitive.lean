import MalleConjectureAndStackyTamagawaSystems.MstPermGroup
import MalleConjectureAndStackyTamagawaSystems.MstPermTranslations

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {α β : Type*}

/-- Transitivity of a displayed permutation subgroup. -/
def PermTransitive (A : Subgroup (Equiv.Perm α)) : Prop :=
  ∀ x y : α, ∃ g ∈ A, g x = y

theorem PermTransitive.wreath {A : Subgroup (Equiv.Perm α)} {H : Subgroup (Equiv.Perm β)}
    (ha : PermTransitive A) (hh : PermTransitive H) : PermTransitive (blockGroup A H) := by
  rintro ⟨y, x⟩ ⟨z, t⟩
  obtain ⟨g, hg, rfl⟩ := ha x t
  obtain ⟨k, hk, rfl⟩ := hh y z
  exact ⟨blockPerm (fun _ => g) k, blockPerm_mem (fun _ => hg) hk, rfl⟩

theorem translation_transitive (α : Type*) [AddGroup α] : PermTransitive (translationGroup α) :=
  fun x y => ⟨Equiv.addLeft (y - x), translation_mem _, sub_add_cancel _ _⟩

theorem PermTransitive.moves [Nontrivial β] {H : Subgroup (Equiv.Perm β)}
    (hh : PermTransitive H) (y : β) : ∃ h ∈ H, h y ≠ y := by
  obtain ⟨z, hz⟩ := exists_ne y
  obtain ⟨h, hk, rfl⟩ := hh y z
  exact ⟨h, hk, hz⟩

end MalleConjectureAndStackyTamagawaSystems
