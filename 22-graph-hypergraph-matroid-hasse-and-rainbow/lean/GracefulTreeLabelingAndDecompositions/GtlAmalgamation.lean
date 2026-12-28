import GracefulTreeLabelingAndDecompositions.GtlJoinLabels
import GracefulTreeLabelingAndDecompositions.GtlComplement

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
variable {m n : ℕ} {f : V → ℕ} {g : W → ℕ} {c : W → Fin 2}
variable {k l : ℕ} {a : V} {b : W}

variable [DecidableEq W]

theorem join_cover (h : IsAlpha G m k f) (s : IsGraceful H n g) (r : f a = k)
    (z : g b = 0) : Covers (wedge G H a b) (m+n) (joinLabel b f g k n) := by
  intro d p q
  by_cases e : d ≤ n
  · obtain ⟨x,y,t,w⟩ := s.covers d p e
    refine ⟨_,_,wedge_right G a b t,?_⟩
    rw [join_right r z,join_right r z]
    unfold gap at *
    omega
  · obtain ⟨x,y,t,w⟩ := h.covers (d-n) (by omega) (by omega)
    exact ⟨_,_,wedge_left H a b t,(inflate_gap h.cross t n).trans (by omega)⟩

variable [Fintype V] [Fintype W]

theorem join_at_cut (h : IsAlpha G m k f) (s : IsGraceful H n g) (r : f a = k)
    (z : g b = 0) : IsGraceful (wedge G H a b) (m+n) (joinLabel b f g k n) :=
  graceful_of_budget ((wedge_count a b).trans (by rw [edge_budget h.toIsGraceful,edge_budget s]))
    (join_bound h s) (join_inj h s z) (join_cover h s r z)

theorem amalgamate_zero (h : IsAlpha G m k f) (s : IsGraceful H n g) (r : f a = 0)
    (z : g b = 0) : Graceful (wedge G H a b) (m+n) :=
  ⟨_,join_at_cut h.inverse s (by simp [inverseLabel,r]) z⟩

theorem amalgamate_max (h : IsAlpha G m k f) (s : IsGraceful H n g) (r : f a = m)
    (z : g b = n) : Graceful (wedge G H a b) (m+n) :=
  amalgamate_zero h.complemented s.complemented (by simp [complement,r]) (by simp [complement,z])

end GracefulTreeLabelingAndDecompositions
