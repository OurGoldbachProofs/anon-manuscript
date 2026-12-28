module
public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdp

/-- Signed permutation on the five pairs of conic pencils. Signs are at the source. -/
abbrev Slot := Fin 5
abbrev Bit := ZMod 2
abbrev Word := Slot → Bit

structure Action (G : Type) [Group G] where
  p : G → Equiv.Perm Slot
  s : G → Slot → ℤ
  unit : ∀ g i, s g i = 1 ∨ s g i = -1
  perm : ∀ g h i, p (g*h) i = p g (p h i)
  twist : ∀ g h i, s (g*h) i = s g (p h i) * s h i
  even : ∀ g, (∑ i, (1 - s g i)) % 4 = 0

variable {G : Type} [Group G] (A : Action G)

theorem Action.perm_one (i : Slot) : A.p 1 i = i := by
  apply (A.p 1).injective
  simpa only [one_mul] using (A.perm 1 1 i).symm

theorem Action.undo (g : G) (i : Slot) : A.p g⁻¹ (A.p g i) = i := by
  rw [← A.perm, inv_mul_cancel, A.perm_one]

theorem Action.sign_one (i : Slot) : A.s 1 i = 1 := by
  have h := A.twist 1 1 i
  rw [one_mul, A.perm_one] at h
  rcases A.unit 1 i with e | e <;> simp_all

theorem Action.square (g : G) (i : Slot) : A.s g i * A.s g i = 1 := by
  rcases A.unit g i with e | e <;> simp [e]

theorem Action.sign_inv (g : G) (i : Slot) : A.s g⁻¹ (A.p g i) = A.s g i := by
  have h := A.twist g⁻¹ g i
  rw [inv_mul_cancel, A.sign_one] at h
  rcases A.unit g i with e | e <;> simp [e] at h ⊢ <;> omega

def Action.Active (i : Slot) : Prop := ∃ g, A.p g i = i ∧ A.s g i = -1

theorem Action.movesActive (g : G) {i : Slot} (hi : A.Active i) : A.Active (A.p g i) := by
  obtain ⟨h, hp, hs⟩ := hi
  refine ⟨g * (h * g⁻¹), ?_, ?_⟩
  · rw [A.perm, A.perm, A.undo, hp]
  · rw [A.twist, A.twist, A.perm, A.undo, hp, hs, A.sign_inv]
    linear_combination -A.square g i

theorem Action.active_iff (g : G) (i : Slot) : A.Active (A.p g i) ↔ A.Active i := by
  refine ⟨fun h => ?_, A.movesActive g⟩
  simpa only [A.undo] using A.movesActive g⁻¹ h

end Qdp
