import GracefulTreeLabelingAndDecompositions.GtlDeltaLabel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
variable {m n : ℕ} {f : V → ℕ} {g : W → ℕ} {c : W → Fin 2}

theorem generalized_delta [Fintype V] [Finite W] (u : IsGraceful G m f)
    (v : IsGraceful H n g) (b : Fintype.card V = m+1)
    (c : H.Coloring (Fin 2)) (a : Sym2 V → W) :
    IsGraceful (delta G H a) (m+(m+1)*n) (deltaLabel m n f g c) := by
  apply graceful_of_budget _ _ (delta_inj u v) (delta_cover u v b c a)
  · apply (delta_count a).trans
    rw [edge_budget u,edge_budget v,b]
  · intro x
    have l := grid_bound v (u.bound x.1) c x.2
    rw [Nat.mul_succ] at l
    unfold deltaLabel
    omega

theorem stanton_zarnke [Fintype V] [Finite W] (s : G.IsTree) (t : H.IsTree)
    (u : Graceful G m) (v : Graceful H n) (a : W) :
    Graceful (delta G H (fun _ => a)) (m+(m+1)*n) := by
  classical
  obtain ⟨_,i⟩ := u
  obtain ⟨_,j⟩ := v
  obtain ⟨r⟩ := delta_color t
  have h := s.card_edgeFinset
  rw [i.edge_count] at h
  exact ⟨_,generalized_delta i j h.symm r _⟩

theorem replicated_root [Fintype V] [Finite W] (u : IsGraceful G m f)
    (v : IsGraceful H n g) (b : Fintype.card V = m+1) (c : H.Coloring (Fin 2))
    (a : Sym2 V → W) {x : V} {y : W} (z : f x = 0) (w : g y = 0) (l : c y = 0) :
    ∃ h, IsGraceful (delta G H a) (m+(m+1)*n) h ∧ h (x,y) = 0 :=
  ⟨_,generalized_delta u v b c a,by simp [deltaLabel,grid,row,z,w,l]⟩

end GracefulTreeLabelingAndDecompositions
