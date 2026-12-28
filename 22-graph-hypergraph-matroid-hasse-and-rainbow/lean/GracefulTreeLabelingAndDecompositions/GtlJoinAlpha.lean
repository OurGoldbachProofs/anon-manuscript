import GracefulTreeLabelingAndDecompositions.GtlAmalgamation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
variable {m n : ℕ} {f : V → ℕ} {g : W → ℕ} {c : W → Fin 2}
variable {k l : ℕ} {a : V} {b : W}

variable [DecidableEq W]

theorem join_cross (h : IsAlpha G m k f) (s : IsAlpha H n l g) (r : f a = k)
    (z : g b = 0) : Crosses (wedge G H a b) (k+l) (joinLabel b f g k n) := by
  intro x y e
  rw [wedge,SimpleGraph.fromEdgeSet_adj] at e
  rcases e.1 with ⟨d,w,t⟩|⟨d,w,t⟩
  · induction d using Sym2.ind with
    | _ u v =>
      have c : G.Adj u v := w
      rw [Sym2.map_mk,Sym2.eq_iff] at t
      rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact inflate_cross h.cross c s.cut
      · exact inflate_cross h.cross c.symm s.cut
  · induction d using Sym2.ind with
    | _ u v =>
      have c : H.Adj u v := w
      have := s.cross c
      rw [Sym2.map_mk,Sym2.eq_iff] at t
      rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rw [join_right r z,join_right r z] <;> omega

theorem amalgamate_alpha [Fintype V] [Fintype W] (h : IsAlpha G m k f) (s : IsAlpha H n l g)
    (r : f a = 0) (z : g b = 0) : Alpha (wedge G H a b) (m+n) := by
  have p : inverseLabel m k (f a) = k := by simp [inverseLabel,r]
  exact ⟨_,_,join_at_cut h.inverse s.toIsGraceful p z,Nat.add_le_add h.cut s.cut,
    join_cross h.inverse s p z⟩

end GracefulTreeLabelingAndDecompositions
