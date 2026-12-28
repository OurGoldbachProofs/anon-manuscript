import GracefulTreeLabelingAndDecompositions.GtlRosaMultiple
import GracefulTreeLabelingAndDecompositions.GtlCaterpillarIso
import GracefulTreeLabelingAndDecompositions.GtlTriple
import GracefulTreeLabelingAndDecompositions.GtlQuadruple

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V : Type} {G : SimpleGraph V} {m k : ℕ} {f : V → ℕ}

theorem graceful_decomposition (h : Graceful G m) :
    ∃ u : Fin (2*m+1) → V → Fin (2*m+1), Decomposes G u := by
  obtain ⟨_,g⟩ := h
  exact ⟨_,rosa_cyclic g⟩

theorem alpha_decomposition (h : Alpha G m) (r : ℕ) :
    ∃ u : Fin r × Fin (2*(r*m)+1) → V → Fin (2*(r*m)+1), Decomposes G u := by
  obtain ⟨_,_,g⟩ := h
  exact ⟨_,rosa_kfold g r⟩

theorem caterpillar_decomposition (s : Caterpillar G m) (r : ℕ) :
    ∃ u : Fin r × Fin (2*(r*m)+1) → V → Fin (2*(r*m)+1), Decomposes G u :=
  alpha_decomposition (caterpillar_alpha s) r

theorem spider_decomposition {p q r s : ℕ} (a : p ≤ q) (b : q ≤ r) (c : r ≤ s)
    (h : Matches G (quadruple p q r s)) :
    ∃ u : Fin (2*(p+q+r+s+4)+1) → V → Fin (2*(p+q+r+s+4)+1), Decomposes G u :=
  graceful_decomposition (four_arm_tree a b c h)

end GracefulTreeLabelingAndDecompositions
