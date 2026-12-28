module
public import QuarticDelPezzoAndKummerBrauerManin.QdpCharacter

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdp

variable {V : Type} [AddCommGroup V] [Fintype V]

/-- Squared Walsh transform for the composite of a quadratic form and a binary trace. -/
theorem walsh_square (q : V → Bit) (B : V → V →+ Bit)
    (h : ∀ u x, q (u+x) = q u + q x + B u x) :
    (∑ x, bitSign (q x))^2 = ∑ u, bitSign (q u) * charMass (B u) := by
  rw [sum_difference (fun x => bitSign (q x))]
  apply Finset.sum_congr rfl
  intro u _
  rw [← orthogonal_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [h,← sign_add,← sign_add,add_right_comm (q u + q x),add_assoc (q u),
    CharTwo.add_self_eq_zero,add_zero]

theorem quadratic_vanish (q : V → Bit) (B : V → V →+ Bit)
    (h : ∀ u x, q (u+x) = q u + q x + B u x)
    (u : V) (hu : B u = 0) (hq : q u ≠ 0) : ∑ x, bitSign (q x) = 0 := by
  have e : (∑ y, bitSign (q (u+y))) = ∑ y, bitSign (q y) :=
    Equiv.sum_comp (Equiv.addLeft u) (fun y => bitSign (q y))
  simp only [h,hu,AddMonoidHom.zero_apply,add_zero,sign_add,← Finset.mul_sum] at e
  rw [show bitSign (q u) = -1 by simp [bitSign,hq]] at e
  omega

end Qdp
