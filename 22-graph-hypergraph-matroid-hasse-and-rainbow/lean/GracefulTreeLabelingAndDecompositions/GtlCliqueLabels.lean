import GracefulTreeLabelingAndDecompositions.GtlComplement

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V : Type} {m : ℕ} {f : V → ℕ}

def Mark (f : V → ℕ) (d : ℕ) : Prop := ∃ x, f x = d

theorem mark_bound (h : IsGraceful (⊤ : SimpleGraph V) m f) {d : ℕ}
    (p : Mark f d) : d ≤ m := by
  obtain ⟨x,rfl⟩ := p
  exact h.bound x

theorem ruler (h : IsGraceful (⊤ : SimpleGraph V) m f) {a b c d : ℕ}
    (p : Mark f a) (q : Mark f b) (r : Mark f c) (s : Mark f d)
    (t : a < b) (e : b-a = d-c) : a = c := by
  obtain ⟨x,rfl⟩ := p
  obtain ⟨y,rfl⟩ := q
  obtain ⟨u,rfl⟩ := r
  obtain ⟨v,rfl⟩ := s
  have l : x ≠ y := fun g => by subst y; omega
  have z : u ≠ v := fun g => by subst v; omega
  rcases h.unique ((SimpleGraph.top_adj _ _).mpr l) ((SimpleGraph.top_adj _ _).mpr z)
      (by unfold gap; omega) with ⟨w,_⟩|⟨r',s'⟩
  · exact congrArg f w
  · subst u v
    omega

theorem near_end (h : IsGraceful (⊤ : SimpleGraph V) m f) {d : ℕ} (p : d < m) :
    ∃ a b, Mark f a ∧ Mark f b ∧ a + (m-d) = b ∧ a ≤ d := by
  obtain ⟨x,y,_,e⟩ := h.oriented (d := m-d) (by omega) (by omega)
  have := h.bound y
  exact ⟨_,_,⟨x,rfl⟩,⟨y,rfl⟩,e,by omega⟩

theorem ruler_normalize (h : Graceful (⊤ : SimpleGraph V) m) (b : 2 ≤ m) :
    ∃ g : V → ℕ, IsGraceful ⊤ m g ∧ Mark g 0 ∧ Mark g 1 ∧ Mark g m := by
  obtain ⟨g,a⟩ := h
  obtain ⟨x,y,_,l,r⟩ := a.extremes (by omega)
  obtain ⟨z,w,⟨u,e⟩,⟨v,t⟩,s,c⟩ := near_end a (d := 1) (by omega)
  by_cases d : z = 1
  · exact ⟨g,a,⟨x,l⟩,⟨u,e.trans d⟩,⟨y,r⟩⟩
  · exact ⟨_,a.complemented,⟨y,by unfold complement; omega⟩,⟨v,by unfold complement; omega⟩,
      ⟨x,by unfold complement; omega⟩⟩

end GracefulTreeLabelingAndDecompositions
