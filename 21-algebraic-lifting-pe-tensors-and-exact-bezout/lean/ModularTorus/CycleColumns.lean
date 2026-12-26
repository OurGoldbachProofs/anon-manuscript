import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ModularTorus.CycleColumns

variable {k ι : Type} [Field k]

def col (e : ι → ι → k) (s : ι → ι) (x : ι → k) (i j : ι) :=
  (1-x i)*e i j + x i*e (s i) j

theorem collision (e : ι → ι → k) (s : ι → ι) (x : ι → k) (i : ι)
    (hi : x i = 1) (hj : x (s i) = 0) :
    col e s x i = col e s x (s i) := by
  funext j
  simp [col, hi, hj]

theorem cycle (e : ι → ι → k) (s : ι → ι)
    (reach : ∀ i j, ∃ n : ℕ, s^[n] i = j)
    (x : ι → k) (hx : ∀ i, x i = 0 ∨ x i = 1)
    (noRep : Function.Injective (col e s x)) :
    (∀ i, x i = 0) ∨ (∀ i, x i = 1) := by
  by_cases h : ∀ i, x i = 0
  · exact Or.inl h
  · obtain ⟨i, hi⟩ := not_forall.mp h
    right
    intro j
    obtain ⟨n, rfl⟩ := reach i j
    induction n with
    | zero => exact (hx i).resolve_left hi
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine (hx _).resolve_left fun hz => ?_
      have hfix := noRep (collision e s x _ ih hz)
      exact one_ne_zero (ih.symm.trans ((congrArg x hfix).trans hz))

theorem constant_cols (e : ι → ι → k) (s : ι → ι) (x : ι → k) :
    ((∀ i, x i = 0) → col e s x = e) ∧
    ((∀ i, x i = 1) → col e s x = e ∘ s) := by
  constructor <;> intro h <;> funext i j <;> simp [col, h]

theorem clause (x y z : k) (a : x = 0 ∨ x = 1) (b : y = 0 ∨ y = 1)
    (c : z = 0 ∨ z = 1) :
    (1-x)*(1-y)*(1-z)-1 ≠ 0 ↔ x = 1 ∨ y = 1 ∨ z = 1 := by
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> rcases c with rfl|rfl <;> simp

theorem nae (x y z : k) (a : x = 0 ∨ x = 1) (b : y = 0 ∨ y = 1)
    (c : z = 0 ∨ z = 1) (odd : (2 : k) ≠ 0) :
    x+y-2*z ≠ 0 ↔ ¬ (x = y ∧ y = z) := by
  have h : (1 : k) - 2 = -1 := by ring
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> rcases c with rfl|rfl <;>
    simp [h, one_add_one_eq_two, odd]

theorem precise_cap (q : ℕ) (h : 3 ≤ q) :
    2*((q-2)+1+1) = 2*q ∧ 2+(q-3)+1 = q := by omega

end ModularTorus.CycleColumns
