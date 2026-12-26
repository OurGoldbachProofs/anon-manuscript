import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace NumberFieldTwoTorsionV5.Geometry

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

/-- The common line is forced into every common bad column. -/
theorem common_columns {K X : Type} [Field K] [AddCommGroup X] [Module K X]
    [FiniteDimensional K X] {I : Type} (P Q : Submodule K X) (N : I → Submodule K X)
    (line : Module.finrank K (P ⊓ Q : Submodule K X) = 1)
    (three : ∀ i, Module.finrank K (N i) = 3)
    (hit : ∀ i, 2 ≤ Module.finrank K (P ⊓ N i : Submodule K X) ∧
                2 ≤ Module.finrank K (Q ⊓ N i : Submodule K X)) :
    P ⊓ Q ≤ ⨅ i, N i :=
  le_iInf fun i => forced_line _ _ _ (three i) line (hit i).1 (hit i).2

/-- A row in a joint realization must retain a candidate with a compatible
partner in every other row. -/
def Supported {I X : Type} (row : I → X → Prop) (distance : X → X → Nat)
    (target : I → I → Nat) (i : I) : Prop :=
  ∃ x, row i x ∧ ∀ j, j ≠ i → ∃ y, row j y ∧ distance x y = target i j

theorem preserve_rows {I X : Type} (row : I → X → Prop) (d : X → X → Nat)
    (t : I → I → Nat) (f : I → X) (valid : ∀ i, row i (f i))
    (metric : ∀ i j, d (f i) (f j) = t i j) : ∀ i, Supported row d t i :=
  fun i => ⟨f i, valid i, fun j _ => ⟨f j, valid j, metric i j⟩⟩

theorem rejection_bound {I X : Type} (row : I → X → Prop) (d : X → X → Nat)
    (t : I → I → Nat) (f : I → X) (valid : ∀ i, row i (f i))
    (metric : ∀ i j, d (f i) (f j) = t i j)
    (bad : Nat) (prune : 11 ≤ bad → ∃ i, ¬Supported row d t i) : bad ≤ 10 := by
  by_contra! h
  obtain ⟨i,hi⟩ := prune h
  exact hi (preserve_rows row d t f valid metric i)

/-- Restoring multiplicative conditions preserves every certified good cell. -/
theorem sixteen_cells (good bad : Nat) (cover : 16 ≤ good + bad) (lim : bad ≤ 10) :
    6 ≤ good := by omega

end NumberFieldTwoTorsionV5.Geometry
