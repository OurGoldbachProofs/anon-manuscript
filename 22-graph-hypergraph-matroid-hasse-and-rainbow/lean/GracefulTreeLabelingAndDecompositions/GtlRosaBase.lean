import GracefulTreeLabelingAndDecompositions.GtlLabels

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V : Type} {G : SimpleGraph V} {m k : ℕ} {f : V → ℕ}

-- Coordinates for a family of starter copies, ordered by the smaller label.
structure Starters (G : SimpleGraph V) (N : ℕ) {I : Type} (p : I → V → ℕ) : Prop where
  bound : ∀ i x, p i x ≤ N
  inj : ∀ i, Function.Injective (p i)
  cover : ∀ d, 1 ≤ d → d ≤ N → ∃ i x y, G.Adj x y ∧ p i x + d = p i y
  rigid : ∀ ⦃i j x y u v d⦄, G.Adj x y → G.Adj u v → 0 < d →
    p i x + d = p i y → p j u + d = p j v → i = j ∧ x = u ∧ y = v

theorem IsGraceful.rigid (h : IsGraceful G m f) {x y u v : V} {d : ℕ}
    (a : G.Adj x y) (b : G.Adj u v) (p : 0 < d)
    (s : f x + d = f y) (t : f u + d = f v) : x = u ∧ y = v := by
  rcases h.unique a b (by unfold gap; omega) with r | ⟨r,w⟩
  · exact r
  · subst x y
    omega

theorem IsGraceful.starters (h : IsGraceful G m f) :
    Starters G m (fun _ : Unit => f) where
  bound _ := h.bound
  inj _ := h.inj
  cover := by
    intro d a b
    obtain ⟨x,y,e,s⟩ := h.oriented a b
    exact ⟨(),x,y,e,s⟩
  rigid := by
    intro i j x y u v d a b p s t
    exact ⟨Subsingleton.elim i j,h.rigid a b p s t⟩

end GracefulTreeLabelingAndDecompositions
