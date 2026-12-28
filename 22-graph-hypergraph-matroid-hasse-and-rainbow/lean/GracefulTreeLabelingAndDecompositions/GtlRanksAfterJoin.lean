import GracefulTreeLabelingAndDecompositions.GtlMarkedBridge
import GracefulTreeLabelingAndDecompositions.GtlComplement

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
variable {m n : ℕ} {f : V → ℕ} {g : W → ℕ} {c : W → Fin 2}
variable {k : ℕ} {a : V} {b : W}

def margin (m a : ℕ) := min a (m-a)

theorem exit_low {y : W} (e : g y ≤ k) :
    blockLabel m k f g (Sum.inr y) = g y := by simp [blockLabel,inflate,e]

theorem exit_high {y : W} (e : k < g y) :
    complement (m+n+1) (blockLabel m k f g) (Sum.inr y) = n-g y := by
  simp only [blockLabel,complement,inflate,ite_eq_right (Nat.not_le.mpr e)]
  omega

theorem margin_growth (h : IsGraceful G m f) (p : k ≤ n) (x : V) :
    margin (m+n+1) (blockLabel m k f g (Sum.inl x)) ≥
      margin m (f x) + min (k+1) (n-k) := by
  have := h.bound x
  simp only [margin,blockLabel]
  omega

theorem old_port_lost (h : IsGraceful G m f) (p : k < n) (x : V)
    (e : 3 ≤ margin m (f x)) :
    3 < margin (m+n+1) (blockLabel m k f g (Sum.inl x)) := by
  have := margin_growth (g := g) h p.le x
  omega

theorem complement_margin (h : IsGraceful G m f) (x : V) :
    margin m (complement m f x) = margin m (f x) := by
  have := h.bound x
  unfold margin complement
  omega

end GracefulTreeLabelingAndDecompositions
