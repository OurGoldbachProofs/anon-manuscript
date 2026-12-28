import GracefulTreeLabelingAndDecompositions.GtlBridgeGraph
import GracefulTreeLabelingAndDecompositions.GtlInflation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
variable {m n : ℕ} {f : V → ℕ} {g : W → ℕ} {c : W → Fin 2}
variable {k : ℕ} {a : V} {b : W}

def blockLabel (m k : ℕ) (f : V → ℕ) (g : W → ℕ) : V ⊕ W → ℕ
  | Sum.inl x => k+1+f x
  | Sum.inr y => inflate k (m+1) (g y)

theorem bridge_bound (h : IsGraceful G m f) (s : IsAlpha H n k g) (x : V ⊕ W) :
    blockLabel m k f g x ≤ m+n+1 := by
  rcases x with x|y
  · have := s.cut
    have := h.bound x
    simp only [blockLabel]
    omega
  · have := s.bound y
    simp only [blockLabel,inflate]
    split <;> omega

theorem bridge_inj (h : IsGraceful G m f) (s : IsAlpha H n k g) :
    Function.Injective (blockLabel m k f g) := by
  rintro (x|x) (y|y) e
  · exact congrArg Sum.inl (h.inj (Nat.add_left_cancel (show k+1+f x = k+1+f y from e)))
  · have := h.bound x
    simp only [blockLabel,inflate] at e
    split at e <;> omega
  · have := h.bound y
    simp only [blockLabel,inflate] at e
    split at e <;> omega
  · exact congrArg Sum.inr (s.inj (inflate_inj k (m+1) e))

theorem bridge_match (t : k < g b) :
    gap (blockLabel m k f g (Sum.inl a)) (blockLabel m k f g (Sum.inr b)) = m+1 ↔
    g b = k+1+f a ∨ k+1+f a = g b + 2*(m+1) := by
  simp only [blockLabel,inflate,ite_eq_right (Nat.not_le.mpr t),gap]
  omega

end GracefulTreeLabelingAndDecompositions
