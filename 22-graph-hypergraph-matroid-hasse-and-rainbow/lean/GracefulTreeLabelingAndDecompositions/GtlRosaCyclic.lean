import GracefulTreeLabelingAndDecompositions.GtlRosaOrbit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V : Type} {G : SimpleGraph V} {m k : ℕ} {f : V → ℕ}

theorem starters_decompose {I : Type} {p : I → V → ℕ} (h : Starters G m p) :
    Decomposes G (orbit h) := by
  refine ⟨h.orbit_inj,?_⟩
  intro x y e
  rcases short_arc e with ⟨a,b⟩ | ⟨a,b⟩
  · obtain ⟨i,u⟩ := h.short_cover x y a b
    exact ⟨i,u,fun _ t => h.short_unique a b t u⟩
  · obtain ⟨i,u⟩ := h.short_cover y x a b
    exact ⟨i,uses_symm u,fun _ t => h.short_unique a b (uses_symm t) u⟩

theorem rosa_cyclic (h : IsGraceful G m f) :
    Decomposes G (fun s : Fin (2*m+1) => orbit h.starters ((),s)) := by
  obtain ⟨i,t⟩ := starters_decompose h.starters
  refine ⟨fun s => i ((),s),?_⟩
  intro x y e
  obtain ⟨⟨u,s⟩,r,w⟩ := t x y e
  cases u
  exact ⟨s,r,fun j a => congrArg Prod.snd (w ((),j) a)⟩

end GracefulTreeLabelingAndDecompositions
