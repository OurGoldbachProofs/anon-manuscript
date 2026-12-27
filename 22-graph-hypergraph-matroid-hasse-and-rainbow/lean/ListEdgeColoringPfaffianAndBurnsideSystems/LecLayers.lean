import ListEdgeColoringPfaffianAndBurnsideSystems.LecRounds
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Field.ZMod

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec

namespace Layers
abbrev F (p : ℕ) := ZMod p
abbrev V (p : ℕ) := ZMod p ⊕ ZMod p

variable {p : ℕ}

def Board (p : ℕ) :=
  {c : V p → Equiv.Perm (V p) // (∀ i, c i i = Sum.inr 0) ∧ ∀ i j, c i j = c j i}

noncomputable instance [NeZero p] : Fintype (Board p) := by
  classical
  unfold Board
  infer_instance

def row (c : Board p) (i : V p) := c.val i

@[simp] theorem diag (c : Board p) (i : V p) : row c i i = Sum.inr 0 := c.property.1 i
theorem flip (c : Board p) (i j : V p) : row c i j = row c j i := c.property.2 i j

@[ext] theorem ext {c d : Board p} (h : ∀ i j, row c i j = row d i j) : c = d := by
  apply Subtype.ext
  funext i
  exact Equiv.ext (h i)

def shift (a b : F p) : Equiv.Perm (V p) :=
  Equiv.Perm.sumCongr (Equiv.addLeft a) (Equiv.addLeft b)

@[simp] theorem shift_l (a b x : F p) : shift a b (.inl x) = .inl (a + x) := rfl
@[simp] theorem shift_r (a b x : F p) : shift a b (.inr x) = .inr (b + x) := rfl

def Stable (a b t : F p) (c : Board p) : Prop :=
  ∀ i j, row c (shift a b i) (shift a b j) = shift t 0 (row c i j)

def SymmetricBoard (p : ℕ) := {c : Board p // ∀ a, Stable a a a c}

def Starter (p : ℕ) := {f : Equiv.Perm (ZMod p) // f 0 = 0 ∧ ∀ x, f (-x) = f x - x}

noncomputable instance [NeZero p] : Fintype (SymmetricBoard p) := by
  classical
  unfold SymmetricBoard
  infer_instance

noncomputable instance [NeZero p] : Fintype (Starter p) := by
  classical
  unfold Starter
  infer_instance

def weight [NeZero p] (c : Board p) : ℤ := ∏ i, (Equiv.Perm.sign (row c i) : ℤ)
def sgn [NeZero p] (f : Starter p) : ℤ := Equiv.Perm.sign f.val

end Layers

end Lec
