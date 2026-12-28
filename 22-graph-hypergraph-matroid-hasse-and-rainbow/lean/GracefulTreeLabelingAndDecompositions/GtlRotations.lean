import GracefulTreeLabelingAndDecompositions.GtlCyclicShift

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V : Type} {G : SimpleGraph V} {m k : ℕ} {f : V → ℕ}

-- An embedding preserves precisely the edges used by that copy. Other host edges
-- on the same vertices need not belong to the copy.
def Uses {I W : Type} (G : SimpleGraph V) (p : I → V → W) (i : I) (x y : W) : Prop :=
  ∃ u v, G.Adj u v ∧ p i u = x ∧ p i v = y

def Decomposes {I W : Type} (G : SimpleGraph V) (p : I → V → W) : Prop :=
  (∀ i, Function.Injective (p i)) ∧ ∀ x y, x ≠ y → ∃! i, Uses G p i x y

theorem uses_symm {I W : Type} {p : I → V → W} {i : I} {x y : W} :
    Uses G p i x y → Uses G p i y x := by
  rintro ⟨u,v,a,r,s⟩
  exact ⟨v,u,a.symm,s,r⟩

theorem short_arc {n : ℕ} {x y : Fin (2*n+1)} (e : x ≠ y) :
    (1 ≤ unturn (2*n+1) x y ∧ unturn (2*n+1) x y ≤ n) ∨
    (1 ≤ unturn (2*n+1) y x ∧ unturn (2*n+1) y x ≤ n) := by
  have := unturn_reverse x.isLt y.isLt (fun r => e (Fin.ext r))
  have := unturn_lt x.isLt y.isLt
  have := unturn_lt y.isLt x.isLt
  omega

theorem rotation_of_forward {n s a b : ℕ} (ha : a ≤ n) (hb : b ≤ n)
    (d : unturn (2*n+1) (turn (2*n+1) s a) (turn (2*n+1) s b) ≤ n)
    :
    a + unturn (2*n+1) (turn (2*n+1) s a) (turn (2*n+1) s b) = b := by
  unfold unturn turn at *
  split_ifs at * <;> omega

end GracefulTreeLabelingAndDecompositions
