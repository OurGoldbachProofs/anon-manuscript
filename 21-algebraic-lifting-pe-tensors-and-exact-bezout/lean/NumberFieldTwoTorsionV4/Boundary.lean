import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace NumberFieldTwoTorsionV4.Boundary

/-- If a three-dimensional space meets two subspaces in planes, it contains
their common line, whenever their mutual intersection is one-dimensional. -/
theorem forced_line {K X : Type} [Field K] [AddCommGroup X] [Module K X]
    [FiniteDimensional K X] (P Q W : Submodule K X)
    (triple : Module.finrank K W = 3)
    (one : Module.finrank K (P ⊓ Q : Submodule K X) = 1)
    (a : 2 ≤ Module.finrank K (P ⊓ W : Submodule K X))
    (b : 2 ≤ Module.finrank K (Q ⊓ W : Submodule K X)) : P ⊓ Q ≤ W := by
  let A := P ⊓ W
  let B := Q ⊓ W
  have bound := Submodule.finrank_mono (show A ⊔ B ≤ W from sup_le inf_le_right inf_le_right)
  have sum := A.finrank_sup_add_finrank_inf_eq B
  have sub : A ⊓ B ≤ P ⊓ Q :=
    inf_le_inf (inf_le_left : A ≤ P) (inf_le_left : B ≤ Q)
  have upper := Submodule.finrank_mono sub
  have ha : 2 ≤ Module.finrank K A := a
  have hb : 2 ≤ Module.finrank K B := b
  have eq := Submodule.eq_of_le_of_finrank_eq sub (by omega)
  exact eq ▸ (show A ⊓ B ≤ W from inf_le_of_left_le inf_le_right)

/-- Any constant row of a transfer splits into the eliminated part and the
smaller transfer. An invertible change of the pivot forces the former to vanish. -/
theorem schur_cancel {K X : Type} [Field K] [AddCommGroup X] [Module K X]
    (p t : X →ₗ[K] K) (s u : X →ₗ[K] X) (onto : Function.Surjective (s - u))
    (constancy : ∀ x, t x + p (s x) = t x + p (u x)) : p = 0 := by
  ext y
  obtain ⟨x,rfl⟩ := onto y
  rw [LinearMap.sub_apply, map_sub, add_left_cancel (constancy x), sub_self]
  rfl

/-- The two odd characters left by the exterior-power test on the
ramified field. A second character detecting the sign is impossible. -/
theorem character_pivot (A : Nat → Prop) (b : Nat) (types : b = 8 ∨ b = 15)
    (possible : ∀ i, A i → i = 7 ∨ i = b)
    (rank : ∃ i j, A i ∧ A j ∧ i ≠ j) :
    A b ∧ A 7 ∧ ∀ i, A i → i ≠ 7 → i = b := by
  obtain ⟨i,j,hi,hj,hne⟩ := rank
  have pi := possible i hi
  have pj := possible j hj
  have nb : b ≠ 7 := by omega
  rcases pi with rfl | rfl <;> rcases pj with rfl | rfl <;> simp_all
  all_goals exact fun k hk hne => (possible k hk).resolve_left hne

theorem obstruction_count (n : Nat) (bound : n ≤ 12) : 4 ≤ 16 - n := by omega

end NumberFieldTwoTorsionV4.Boundary
