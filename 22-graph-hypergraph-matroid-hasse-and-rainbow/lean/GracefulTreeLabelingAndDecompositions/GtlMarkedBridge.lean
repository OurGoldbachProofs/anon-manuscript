import GracefulTreeLabelingAndDecompositions.GtlBridgeLabel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
variable {m n : ℕ} {f : V → ℕ} {g : W → ℕ} {c : W → Fin 2}
variable {k : ℕ} {a : V} {b : W}

theorem marked_cover (h : IsGraceful G m f) (s : IsAlpha H n k g)
    (r : g b = k+1+f a) :
    Covers (bridge G H a b) (m+n+1) (blockLabel m k f g) := by
  intro d p q
  by_cases t : d ≤ m
  · obtain ⟨x,y,e,u⟩ := h.covers d p t
    refine ⟨_,_,bridge_left H a b e,?_⟩
    simp only [blockLabel,gap,Nat.add_sub_add_left]
    exact u
  by_cases j : d = m+1
  · exact ⟨_,_,bridge_link G H a b,
      ((bridge_match (m := m) (by omega)).mpr (.inl r)).trans j.symm⟩
  obtain ⟨x,y,e,u⟩ := s.covers (d-(m+1)) (by omega) (by omega)
  exact ⟨_,_,bridge_right G a b e,(inflate_gap s.cross e (m+1)).trans (by omega)⟩

theorem marked_join [Fintype V] [Fintype W] (h : IsGraceful G m f)
    (s : IsAlpha H n k g) (r : g b = k+1+f a) :
    IsGraceful (bridge G H a b) (m+n+1) (blockLabel m k f g) :=
  graceful_of_budget ((bridge_count a b).trans (by rw [edge_budget h,edge_budget s.toIsGraceful]))
    (bridge_bound h s) (bridge_inj h s) (marked_cover h s r)

theorem marked_necessary (h : IsGraceful G m f) (t : k < g b)
    (e : gap (blockLabel m k f g (Sum.inl a)) (blockLabel m k f g (Sum.inr b)) = m+1) :
    g b = k+1+f a := by
  have := h.bound a
  rcases (bridge_match t).mp e with r|r <;> omega

end GracefulTreeLabelingAndDecompositions
