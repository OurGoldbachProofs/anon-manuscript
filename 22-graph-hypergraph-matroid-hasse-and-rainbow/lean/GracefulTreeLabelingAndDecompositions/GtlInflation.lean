import GracefulTreeLabelingAndDecompositions.GtlAlphaInverse

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V : Type} {G : SimpleGraph V} {m k : ℕ} {f : V → ℕ}

def inflate (k n a : ℕ) := if a ≤ k then a else a+n

theorem inflate_inj (k n : ℕ) : Function.Injective (inflate k n) := by
  intro a b e
  unfold inflate at e
  split_ifs at e <;> omega

theorem inflate_gap {x y : V} (p : Crosses G k f) (h : G.Adj x y) (n : ℕ) :
    gap (inflate k n (f x)) (inflate k n (f y)) = n + gap (f x) (f y) := by
  have := p h
  unfold inflate gap
  split_ifs <;> omega

theorem inflate_cross {x y : V} (p : Crosses G k f) (h : G.Adj x y) {n r : ℕ} (l : r ≤ n) :
    (inflate k n (f x) ≤ k+r ∧ k+r < inflate k n (f y)) ∨
    (inflate k n (f y) ≤ k+r ∧ k+r < inflate k n (f x)) := by
  have := p h
  unfold inflate
  split_ifs <;> omega

theorem inflate_collision {n a b : ℕ} (p : b ≤ n) (e : inflate k n a = k+b) :
    a = k ∧ b = 0 := by unfold inflate at e; split_ifs at e <;> omega

end GracefulTreeLabelingAndDecompositions
