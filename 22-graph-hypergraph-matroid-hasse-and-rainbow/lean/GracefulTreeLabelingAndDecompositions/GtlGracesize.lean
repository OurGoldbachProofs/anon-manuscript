import GracefulTreeLabelingAndDecompositions.GtlEdgeCount

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V : Type} {G : SimpleGraph V} {m k : ℕ} {f : V → ℕ}

-- Only bounded injections are allowed, as in the ordinary tree problem.
noncomputable def gracesize (G : SimpleGraph V) [Fintype G.edgeSet] (m : ℕ) : ℕ :=
  sSup {s : ℕ | ∃ g : V → ℕ, (∀ x, g x ≤ m) ∧ Function.Injective g ∧ s = (spectrum G g).card}

variable [Fintype G.edgeSet]

theorem gracesize_le (G : SimpleGraph V) [Fintype G.edgeSet] (m : ℕ) :
    gracesize G m ≤ G.edgeFinset.card := by
  apply csSup_le'
  rintro _ ⟨g,_,_,rfl⟩
  exact Finset.card_image_le

theorem spectrum_le_gracesize (b : ∀ x, f x ≤ m) (i : Function.Injective f) :
    (spectrum G f).card ≤ gracesize G m := by
  apply le_csSup _ (show (spectrum G f).card ∈ {s : ℕ | ∃ g : V → ℕ,
    (∀ x, g x ≤ m) ∧ Function.Injective g ∧ s = (spectrum G g).card} from ⟨f,b,i,rfl⟩)
  refine ⟨G.edgeFinset.card,?_⟩
  rintro _ ⟨g,_,_,rfl⟩
  exact Finset.card_image_le

theorem IsGraceful.gracesize_eq (h : IsGraceful G m f) : gracesize G m = m := by
  have a := spectrum_le_gracesize (G := G) h.bound h.inj
  rw [spectrum_card.mpr h.unique] at a
  exact (le_antisymm (gracesize_le G m) a).trans h.edge_count

end GracefulTreeLabelingAndDecompositions
