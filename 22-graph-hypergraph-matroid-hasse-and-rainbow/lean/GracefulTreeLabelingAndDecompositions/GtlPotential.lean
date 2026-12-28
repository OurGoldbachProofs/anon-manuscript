import GracefulTreeLabelingAndDecompositions.GtlLabels
import Mathlib.Combinatorics.SimpleGraph.Diam

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V : Type} {G : SimpleGraph V} {m k : ℕ} {f : V → ℕ}

def UnitStep (G : SimpleGraph V) (u : V → ℕ) : Prop :=
  ∀ ⦃x y⦄, G.Adj x y → gap (u x) (u y) ≤ 1

theorem step_walk (h : UnitStep G f) {x y : V} (p : G.Walk x y) :
    f y ≤ f x + p.length := by
  induction p with
  | nil => simp
  | cons e _ ih =>
    have := h e
    unfold gap at this
    rw [SimpleGraph.Walk.length_cons]
    omega

theorem diameter_certificate [Finite V] [Nonempty V] (h : G.Connected)
    (u : UnitStep G f) (o : V) (b : ∀ x, G.dist o x ≤ m)
    {x y : V} (e : f x+2*m ≤ f y) : G.diam = 2*m := by
  obtain ⟨w,t⟩ := h.exists_walk_length_eq_dist x y
  have l := step_walk u w
  have r : G.dist x y ≤ G.diam := SimpleGraph.dist_le_diam
    (SimpleGraph.connected_iff_ediam_ne_top.mp h)
  obtain ⟨a,d,j⟩ := SimpleGraph.exists_dist_eq_diam (G := G)
  have s : G.dist a d ≤ G.dist a o + G.dist o d := h.dist_triangle
  rw [SimpleGraph.dist_comm (u := a) (v := o)] at s
  have := b a
  have := b d
  omega

end GracefulTreeLabelingAndDecompositions
