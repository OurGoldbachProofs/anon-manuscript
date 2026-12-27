import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Nat.Prime.Factorial

import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Anti

variable {m p : ℕ}

abbrev I (m : ℕ) := Fin m × Bool

def hit (d : I m ≃ Fin (2 * m)) (σ : Equiv.Perm (I m)) : Prop :=
  ∀ a : Fin m, (d (σ (a, false))).val + (d (σ (a, true))).val = 2 * m - 1

instance (d : I m ≃ Fin (2 * m)) : DecidablePred (hit d) := by
  intro σ
  unfold hit
  infer_instance

def term (d : I m ≃ Fin (2 * m)) (σ : Equiv.Perm (I m)) : ZMod p :=
  if hit d σ then
    (Equiv.Perm.sign σ : ℤ) * ∏ a : Fin m, (-1 : ZMod p) ^ (2 * m - (d (σ (a, true))).val)
  else 0

/-- Place each pair on opposite ends of the antidiagonal. -/
def place : I m → Fin (2 * m)
  | (a, false) => ⟨a.val, by omega⟩
  | (a, true) => ⟨2 * m - 1 - a.val, by omega⟩

theorem place_inj (m : ℕ) : Function.Injective (place (m := m)) := by
  rintro ⟨a, b⟩ ⟨x, y⟩ h
  have e := congrArg Fin.val h
  cases b <;> cases y <;> simp only [place] at e
  · exact Prod.ext (show a = x from Fin.ext (by omega)) rfl
  · omega
  · omega
  exact Prod.ext (show a = x from Fin.ext (by omega)) rfl

def mirror (m : ℕ) : I m ≃ Fin (2 * m) :=
  Equiv.ofBijective place ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨place_inj m, by simp [I, mul_comm]⟩)

@[simp] theorem mirror_left (a : Fin m) :
    (mirror m (a, false)).val = a.val := rfl

@[simp] theorem mirror_right (a : Fin m) :
    (mirror m (a, true)).val = 2 * m - 1 - a.val := rfl

theorem mirror_pair {x y : I m} (h : (mirror m x).val + (mirror m y).val = 2 * m - 1) :
    x.1 = y.1 := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨i, j⟩
  change a = i
  apply Fin.ext
  cases b <;> cases j <;> simp only [mirror_left, mirror_right] at h <;> omega

theorem mirror_sum (a : Fin m) (b c : Bool) (h : b ≠ c) :
    (mirror m (a, b)).val + (mirror m (a, c)).val = 2 * m - 1 := by
  cases b <;> cases c
  · exact (h rfl).elim
  · rw [mirror_left, mirror_right]; omega
  · rw [mirror_left, mirror_right]; omega
  exact (h rfl).elim

def anchor (d : I m ≃ Fin (2 * m)) : Equiv.Perm (I m) := (mirror m).trans d.symm

@[simp] theorem anchor_place (d : I m ≃ Fin (2 * m)) (x : I m) :
    d (anchor d x) = mirror m x := d.apply_symm_apply _

end Lec.Anti
