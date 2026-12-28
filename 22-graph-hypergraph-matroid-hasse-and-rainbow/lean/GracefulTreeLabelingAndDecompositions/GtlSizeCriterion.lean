import GracefulTreeLabelingAndDecompositions.GtlGracesize
import Mathlib.Order.ConditionallyCompleteLattice.Finset

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V : Type} {G : SimpleGraph V} {m k : ℕ} {f : V → ℕ}

variable [Fintype G.edgeSet]

theorem graceful_iff_size (e : G.edgeFinset.card = m)
    (t : ∃ g : V → ℕ, (∀ x, g x ≤ m) ∧ Function.Injective g) :
    Graceful G m ↔ gracesize G m = m := by
  constructor
  · rintro ⟨_,h⟩
    exact h.gracesize_eq
  · intro b
    let S := {s : ℕ | ∃ g : V → ℕ, (∀ x, g x ≤ m) ∧ Function.Injective g ∧
      s = (spectrum G g).card}
    obtain ⟨g,p,q⟩ := t
    have n : S.Nonempty := ⟨_,g,p,q,rfl⟩
    have l : S ⊆ Set.Iic m := by
      rintro _ ⟨u,_,_,rfl⟩
      exact (Finset.card_image_le (f := weight u) (s := G.edgeFinset)).trans e.le
    have r : gracesize G m ∈ S := n.csSup_mem ((Set.finite_Iic m).subset l)
    obtain ⟨v,h,i,w⟩ := r
    exact ⟨_,graceful_of_distinct e h i (spectrum_card.mp (w.symm.trans (b.trans e.symm)))⟩

theorem tree_gracesize [Fintype V] (h : G.IsTree) :
    Graceful G G.edgeFinset.card ↔ gracesize G G.edgeFinset.card = G.edgeFinset.card := by
  apply graceful_iff_size rfl
  let u := Fintype.equivFin V
  have := h.card_edgeFinset
  exact ⟨fun x => (u x).val,fun x => by have := (u x).isLt; dsimp; omega,
    Fin.val_injective.comp u.injective⟩

end GracefulTreeLabelingAndDecompositions
