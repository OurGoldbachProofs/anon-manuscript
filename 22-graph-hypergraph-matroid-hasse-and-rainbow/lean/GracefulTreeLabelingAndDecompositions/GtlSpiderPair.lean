import GracefulTreeLabelingAndDecompositions.GtlPathSocket
import GracefulTreeLabelingAndDecompositions.GtlAmalgamation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
variable {m n : ℕ} {f : V → ℕ} {g : W → ℕ} {c : W → Fin 2}
variable {k l : ℕ} {a : V} {b : W}

def onPair (p q : ℕ) (H : SimpleGraph W) [DecidableEq W] (b : W) :=
  wedge (SimpleGraph.pathGraph (p+q+1)) H (⟨p,by omega⟩ : Fin (p+q+1)) b

theorem attach_pair [Fintype W] [DecidableEq W] {p q : ℕ} (s : p < q)
    (h : IsGraceful H n g) {b : W} (z : g b = 0) :
    Graceful (onPair p q H b) (p+q+n) := by
  obtain ⟨_,_,r,t⟩ := path_socket s
  exact amalgamate_zero r h t z

end GracefulTreeLabelingAndDecompositions
