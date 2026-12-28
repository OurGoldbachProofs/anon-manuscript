import GracefulTreeLabelingAndDecompositions.GtlLabels

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
variable {m n : ℕ} {f : V → ℕ} {g : W → ℕ} {c : W → Fin 2}

theorem pull_graceful (e : H ≃g G) (h : IsGraceful G m f) :
    IsGraceful H m (fun x => f (e x)) where
  bound x := h.bound _
  inj := h.inj.comp e.injective
  covers := by
    intro t a b
    obtain ⟨x,y,s,r⟩ := h.covers t a b
    exact ⟨e.symm x,e.symm y,e.symm.map_adj_iff.mpr s,by simpa using r⟩
  unique := by
    intro x y u v a b r
    rcases h.unique (e.map_adj_iff.mpr a) (e.map_adj_iff.mpr b) r with
      ⟨i,j⟩|⟨i,j⟩
    · exact Or.inl ⟨e.injective i,e.injective j⟩
    · exact Or.inr ⟨e.injective i,e.injective j⟩

theorem pull_alpha (e : H ≃g G) {k : ℕ} (h : IsAlpha G m k f) :
    IsAlpha H m k (fun x => f (e x)) :=
  ⟨pull_graceful e h.toIsGraceful,h.cut,fun {_ _} a => h.cross (e.map_adj_iff.mpr a)⟩

end GracefulTreeLabelingAndDecompositions
