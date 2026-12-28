import VizingCartesianDominationSystems.VcdSun
import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}

theorem edgeless_pack (hn : ∀ x y, ¬ G.Adj x y) : rho G = gamma G := by
  have h : Pack G Finset.univ := by
    intro x
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    exact (((selected.mp ha).2.resolve_right (hn _ _)).symm.trans
      ((selected.mp hb).2.resolve_right (hn _ _)))
  exact le_antisymm (rho_le G) ((cost_card G Finset.univ).trans (pack_le G h))

theorem multipartite (hg : G.IsCompleteMultipartite) (H : SimpleGraph W) : Sharp G H := by
  classical
  by_cases h : ∃ x y, G.Adj x y
  · obtain ⟨x,y,he⟩ := h
    have hi : Dominates G {x,y} := by
      intro z
      by_cases e : G.Adj x z
      · exact ⟨x,by simp,Or.inr e.symm⟩
      · exact ⟨y,by simp,Or.inr (by by_contra hn; exact hg.trans _ _ _ e hn he)⟩
    have hz := (gamma_le G hi).trans (Finset.card_insert_le _ _)
    rw [Finset.card_singleton] at hz
    exact small (by omega) H
  · push Not at h
    exact sharp_pack (edgeless_pack h) H

theorem complete (V : Type*) [Fintype V] (H : SimpleGraph W) :
    Sharp (SimpleGraph.completeGraph V) H :=
  multipartite SimpleGraph.IsCompleteMultipartite.top H

end VizingCartesianDominationSystems
