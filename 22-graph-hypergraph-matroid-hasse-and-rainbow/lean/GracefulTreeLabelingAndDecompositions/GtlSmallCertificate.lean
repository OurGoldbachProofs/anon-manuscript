import GracefulTreeLabelingAndDecompositions.GtlEdgeCount
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V : Type} {G : SimpleGraph V} {m k : ℕ} {f : V → ℕ}

theorem graceful_of_finite (b : ∀ x, f x ≤ m) (i : ∀ x y, f x = f y → x = y)
    (c : ∀ d : Fin m, ∃ x y, G.Adj x y ∧ gap (f x) (f y) = d.val+1)
    (r : ∀ x y u v, G.Adj x y → G.Adj u v → gap (f x) (f y) = gap (f u) (f v) →
      (x = u ∧ y = v ∨ x = v ∧ y = u)) : IsGraceful G m f := by
  refine ⟨b,fun {x y} => i x y,?_,fun {x y u v} => r x y u v⟩
  intro d p q
  obtain ⟨x,y,a,e⟩ := c ⟨d-1,by omega⟩
  exact ⟨x,y,a,e.trans (by dsimp; omega)⟩

theorem graceful_of_tree [Fintype V] (t : G.IsTree) (c : Fintype.card V = m+1)
    (b : ∀ x, f x ≤ m) (i : Function.Injective f) (s : Covers G m f) :
    IsGraceful G m f := by
  classical
  have a := t.card_edgeFinset
  exact graceful_of_cover (by omega) b i s

theorem no_duplicate (h : IsGraceful G m f) {x y u v : V} (a : G.Adj x y)
    (b : G.Adj u v) (l : ¬(x = u ∧ y = v ∨ x = v ∧ y = u)) :
    gap (f x) (f y) ≠ gap (f u) (f v) := fun e => l (h.unique a b e)

end GracefulTreeLabelingAndDecompositions
