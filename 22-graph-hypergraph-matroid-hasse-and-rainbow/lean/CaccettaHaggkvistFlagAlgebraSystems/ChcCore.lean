import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

variable {V : Type} (A : V → V → Prop)

def Loopless : Prop := ∀ x, ¬ A x x

def Oriented : Prop := ∀ ⦃x y⦄, A x y → ¬ A y x

def Triangle : Prop := ∃ x y z, A x y ∧ A y z ∧ A z x

def Short (r : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ k ≤ r ∧ ∃ f : ℕ → V, f k = f 0 ∧ ∀ i < k, A (f i) (f (i+1))

theorem Oriented.loopless {A : V → V → Prop} (h : Oriented A) : Loopless A :=
  fun _ e => h e e

variable [Fintype V]

noncomputable def out (x : V) : Finset V := by
  classical
  exact Finset.univ.filter (A x)

@[simp] theorem mem_out {A : V → V → Prop} {x y : V} : y ∈ out A x ↔ A x y := by
  classical
  simp [out]

def MinOut (d : ℕ) : Prop := ∀ x, d ≤ (out A x).card

def Regular (d : ℕ) : Prop := ∀ x, (out A x).card = d

noncomputable def delta [Nonempty V] : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty fun x => (out A x).card

theorem minOut_delta [Nonempty V] : MinOut A (delta A) :=
  fun x => Finset.inf'_le _ (Finset.mem_univ x)

theorem minOut_iff [Nonempty V] {d : ℕ} : MinOut A d ↔ d ≤ delta A :=
  ⟨fun h => Finset.le_inf' _ _ fun x _ => h x, fun h x => h.trans (minOut_delta A x)⟩

end Chc
