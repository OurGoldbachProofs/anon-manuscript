import Mathlib.GroupTheory.Nilpotent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

open scoped commutatorElement

-- Recursive KNS product inside a fixed ambient group. The intersection is unrestricted.
inductive Kns {G : Type} [Group G] : Subgroup G → Prop
  | base : Kns ⊥
  | step (H A B : Subgroup G) (ha : A ≤ H) (hb : B < H)
      (normal : ∀ a ∈ A, ∀ g ∈ H, ⁅a,g⁆ ∈ A)
      (abelian : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
      (cover : ∀ g ∈ H, ∃ a ∈ A, ∃ b ∈ B, g = a * b)
      (rec : Kns B) : Kns H

def Semiabelian (G : Type) [Group G] : Prop := Kns (⊤ : Subgroup G)

theorem commutative_kns {G : Type} [Group G] (H : Subgroup G)
    (h : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a) : Kns H := by
  rcases eq_or_ne H ⊥ with e|ne
  · rw [e]
    exact .base
  apply Kns.step H H ⊥ le_rfl (bot_lt_iff_ne_bot.mpr ne) _ h _ .base
  · exact fun a ha g hg => H.mul_mem (H.mul_mem (H.mul_mem ha hg) (H.inv_mem ha)) (H.inv_mem hg)
  · exact fun g hg => ⟨g,hg,1,Subgroup.one_mem _,(mul_one g).symm⟩

theorem kns_normal_criterion {G : Type} [Group G] (H A : Subgroup G) :
    (∀ a ∈ A, ∀ g ∈ H, ⁅a,g⁆ ∈ A) ↔ ∀ a ∈ A, ∀ g ∈ H, g * a * g⁻¹ ∈ A := by
  constructor
  · intro h a h₁ g h₂
    have hh := A.mul_mem h₁ (h a⁻¹ (A.inv_mem h₁) g h₂)
    simpa [commutatorElement_def, mul_assoc] using hh
  · intro h a h₁ g h₂
    simpa [commutatorElement_def, mul_assoc] using A.mul_mem h₁ (h a⁻¹ (A.inv_mem h₁) g h₂)

end BostonMarkinMinimalRamificationLifting

end
