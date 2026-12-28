import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type}

-- Matching deletions and the separate card isomorphisms are both recorded.
-- Rows are extended to the missing vertex for ease of tabulation.
def AlgDeckVia (P : V → (V → V) → Prop) : Prop :=
  ∃ p : Equiv.Perm V, ∀ v, ∃ q : Equiv.Perm V, q v = p v ∧ P v q

theorem algDeckFromRows [Finite V] (P : V → (V → V) → Prop) (f : V → V → V)
    (h : (∀ a b, f a a = f b b → a = b) ∧
      (∀ v a b, f v a = f v b → a = b) ∧ ∀ v, P v (f v)) :
    AlgDeckVia P := by
  have hd : Function.Injective (fun v => f v v) := fun _ _ e => h.1 _ _ e
  have hr (v) : Function.Injective (f v) := fun _ _ e => h.2.1 _ _ _ e
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hd), fun v =>
    ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (hr v)), rfl, h.2.2 v⟩⟩

def AlgTour (A : V → V → Bool) : Prop :=
  (∀ x, A x x = false) ∧ ∀ x y, x ≠ y → A x y ≠ A y x

def AlgDirectedIso (A B : V → V → Bool) : Prop :=
  ∃ p : Equiv.Perm V, ∀ x y, A x y = B (p x) (p y)

def AlgDirectedDeck (A B : V → V → Bool) : Prop :=
  AlgDeckVia fun v p => ∀ x y, x ≠ v → y ≠ v → A x y = B (p x) (p y)

def algArc {n : ℕ} (rows : Fin n → ℕ) (i j : Fin n) : Bool :=
  (rows i).testBit j.val

end GraphReconstructionDeckAndAlgebraicSystems
