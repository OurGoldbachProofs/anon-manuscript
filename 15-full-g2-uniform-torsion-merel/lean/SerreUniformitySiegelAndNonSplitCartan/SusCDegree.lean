import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Cartan

open Matrix
variable {k : Type*} [Field k]

/-- All formulae are in positive characteristic with integral orders. -/
theorem linear_order [Finite k] :
    Nat.card (GL (Fin 2) k) = (Nat.card k ^ 2 - 1) * (Nat.card k * (Nat.card k - 1)) := by
  let := Fintype.ofFinite k
  rw [Matrix.card_GL_field, Fin.prod_univ_two, Nat.card_eq_fintype_card]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, sq]
  congr 1; rw [Nat.mul_sub, mul_one]

theorem linear_index [Finite k] (H : Subgroup (GL (Fin 2) k)) (a b : ℕ)
    (h : Nat.card H * b = Nat.card (GL (Fin 2) k) * a) :
    H.index * a = b := by
  rw [← H.card_mul_index, mul_assoc] at h
  exact (Nat.eq_of_mul_eq_mul_left Nat.card_pos h).symm

theorem card_doubled {G : Type*} [Group G] (H : Subgroup G) (j : G)
    (hj : j ∈ Subgroup.normalizer (H : Set G)) (hn : j ∉ H)
    (hc : ∀ g ∈ Subgroup.normalizer (H : Set G), g ∈ H ∨ g * j⁻¹ ∈ H) :
    Nat.card (Subgroup.normalizer (H : Set G)) = 2 * Nat.card H := by
  let M := Subgroup.normalizer (H : Set G)
  let f : Bool × H → M := fun (b,x) =>
    if b then ⟨x.val * j, M.mul_mem (Subgroup.le_normalizer x.property) hj⟩
    else ⟨x.val, Subgroup.le_normalizer x.property⟩
  have inj : Function.Injective f := by
    rintro ⟨b,x⟩ ⟨c,y⟩ h
    have h' := congrArg Subtype.val h
    cases b <;> cases c <;> simp [f] at h' ⊢
    · exact h'
    · exact (hn ((H.mul_mem_cancel_left y.property).mp (h' ▸ x.property))).elim
    · exact (hn ((H.mul_mem_cancel_left x.property).mp (h'.symm ▸ y.property))).elim
    · exact h'
  have surj : Function.Surjective f := by
    rintro ⟨g,h⟩
    rcases hc g h with h1|h2
    · exact ⟨(false,⟨g,h1⟩),rfl⟩
    · exact ⟨(true,⟨_,h2⟩),Subtype.ext (inv_mul_cancel_right g j)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩), Nat.card_prod]
  simp

end SerreUniformitySiegelAndNonSplitCartan.Cartan
