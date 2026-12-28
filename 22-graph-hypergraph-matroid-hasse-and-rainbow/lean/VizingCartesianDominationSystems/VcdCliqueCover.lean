import VizingCartesianDominationSystems.VcdFairCount
import VizingCartesianDominationSystems.VcdExtensions

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

def CliquePartition (Q : Finset V) (f : V → V) :=
  Assignment G Finset.univ Q f ∧ Q.card = gamma G ∧
    ∀ x y, f x = f y → Near G x y

theorem clique_fair {Q : Finset V} {f : V → V} (h : CliquePartition G Q f) :
    Fair G Finset.univ Q f := by
  intro D
  refine count_cells h.1 h.2.1 (sub_select _ _) ?_
  intro z hz
  rcases (selected.mp hz).2 with ⟨y,hy,hs⟩|hc
  · intro x hx
    exact ⟨y,hy,h.2.2 x y ((selected.mp hx).2.trans (selected.mp hs).2.symm)⟩
  · exact hc

theorem barcalkin_german {Q : Finset V} {f : V → V}
    (h : CliquePartition G Q f) {W : Type*} [Fintype W] (H : SimpleGraph W) : Sharp G H := by
  unfold Sharp
  rw [← h.2.1]
  exact reception G _ _ _ (clique_fair G h) H

theorem spanning_cliques {J : SimpleGraph V} (hs : G ≤ J) (he : gamma J = gamma G)
    {Q : Finset V} {f : V → V} (h : CliquePartition J Q f)
    {W : Type*} [Fintype W] (H : SimpleGraph W) : Sharp G H :=
  spanning hs he.ge (barcalkin_german J h H)

end VizingCartesianDominationSystems
