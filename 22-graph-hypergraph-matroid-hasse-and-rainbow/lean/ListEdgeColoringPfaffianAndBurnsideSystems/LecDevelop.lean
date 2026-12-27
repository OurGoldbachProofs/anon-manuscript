import ListEdgeColoringPfaffianAndBurnsideSystems.LecWalls
import ListEdgeColoringPfaffianAndBurnsideSystems.LecOrbitResidue
import ListEdgeColoringPfaffianAndBurnsideSystems.LecLayers
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Abel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec

namespace Cyclic

variable {p : ℕ}

def Invariant (c : Rounds (ZMod p)) : Prop :=
  ∀ a : ZMod p, Rounds.rename (Equiv.addLeft a) c = c

def develop (f : Layers.Starter p) : Rounds (ZMod p) :=
  ⟨fun i => (Equiv.addLeft i).permCongr f.val, by
    constructor
    · intro i
      change i + f.val (-i + i) = i
      rw [neg_add_cancel, f.property.1, add_zero]
    intro i j
    change i + f.val (-i + j) = j + f.val (-j + i)
    rw [show -j + i = -(-i + j) by abel, f.property.2]
    abel⟩

theorem develop_invariant (f : Layers.Starter p) : Invariant (develop f) := by
  intro a
  rw [Rounds.fixed_iff]
  intro i j
  change (a + i) + f.val (-(a + i) + (a + j)) = a + (i + f.val (-i + j))
  rw [show -(a + i) + (a + j) = -i + j by abel, add_assoc]

def starter (c : Rounds (ZMod p)) (h : Invariant c) : Layers.Starter p :=
  ⟨c.row 0, c.diag 0, by
    intro i
    have eq := (Rounds.fixed_iff _ _).mp (h (-i)) i 0
    change c.row (-i + i) (-i + 0) = -i + c.row i 0 at eq
    rw [neg_add_cancel, add_zero, c.flip i 0] at eq
    rw [eq, sub_eq_add_neg, add_comm]⟩

def fold (p : ℕ) : Layers.Starter p ≃ {c : Rounds (ZMod p) // Invariant c} where
  toFun f := ⟨develop f, develop_invariant f⟩
  invFun c := starter c.val c.property
  left_inv f := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    change 0 + f.val (-0 + x) = f.val x
    simp
  right_inv c := by
    apply Subtype.ext
    apply Rounds.ext
    intro i j
    change i + c.val.row 0 (-i + j) = c.val.row i j
    have eq := (Rounds.fixed_iff _ _).mp (c.property i) 0 (-i + j)
    change c.val.row (i + 0) (i + (-i + j)) = _ at eq
    rw [add_zero, add_neg_cancel_left] at eq
    exact eq.symm

variable [Fact p.Prime]

theorem all_shifts {P : ZMod p → Prop} (zero : P 0)
    (add : ∀ a b, P a → P b → P (a + b)) {g : ZMod p} (ne : g ≠ 0)
    (h : P g) (x : ZMod p) : P x := by
  have step (n : ℕ) : P (n * g) := by
    induction n with
    | zero => simpa using zero
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul]; exact add _ _ ih h
  simpa [ZMod.natCast_zmod_val, div_mul_cancel₀ _ ne] using step (x / g).val

theorem single {c : Rounds (ZMod p)} {g : ZMod p} (ne : g ≠ 0) :
    Rounds.rename (Equiv.addLeft g) c = c ↔ Invariant c := by
  refine ⟨fun h => all_shifts (P := fun a => Rounds.rename (Equiv.addLeft a) c = c)
    ?_ ?_ ne h, fun h => h g⟩
  · rw [Rounds.fixed_iff]
    intro i j
    simp
  intro a b ha hb
  rw [show Equiv.addLeft (a + b) = (Equiv.addLeft b).trans (Equiv.addLeft a) by
    ext z; exact add_assoc a b z, ← Rounds.rename_comp, hb, ha]

end Cyclic

end Lec
