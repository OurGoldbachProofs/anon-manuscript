import GracefulTreeLabelingAndDecompositions.GtlBudget
import Mathlib.Data.Fintype.Sum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
variable {m n : ℕ} {f : V → ℕ} {g : W → ℕ} {c : W → Fin 2}

def bridge (G : SimpleGraph V) (H : SimpleGraph W) (x : V) (y : W) : SimpleGraph (V ⊕ W) :=
  SimpleGraph.fromEdgeSet
    (insert s(Sum.inl x,Sum.inr y)
      (Sym2.map Sum.inl '' G.edgeSet ∪ Sym2.map Sum.inr '' H.edgeSet))

theorem bridge_link (G : SimpleGraph V) (H : SimpleGraph W) (x : V) (y : W) :
    (bridge G H x y).Adj (Sum.inl x) (Sum.inr y) := by
  rw [bridge,SimpleGraph.fromEdgeSet_adj]
  exact ⟨Set.mem_insert _ _,by simp⟩

theorem bridge_left (H : SimpleGraph W) (a : V) (b : W) {x y : V} (e : G.Adj x y) :
    (bridge G H a b).Adj (Sum.inl x) (Sum.inl y) := by
  rw [bridge,SimpleGraph.fromEdgeSet_adj]
  exact ⟨Set.mem_insert_of_mem _ (Or.inl ⟨s(x,y),e,rfl⟩),fun w => e.ne (Sum.inl.inj w)⟩

theorem bridge_right (G : SimpleGraph V) (a : V) (b : W) {x y : W} (e : H.Adj x y) :
    (bridge G H a b).Adj (Sum.inr x) (Sum.inr y) := by
  rw [bridge,SimpleGraph.fromEdgeSet_adj]
  exact ⟨Set.mem_insert_of_mem _ (Or.inr ⟨s(x,y),e,rfl⟩),fun w => e.ne (Sum.inr.inj w)⟩

theorem bridge_count [Fintype V] [Fintype W] (a : V) (b : W) :
    (bridge G H a b).edgeSet.ncard ≤ G.edgeSet.ncard + H.edgeSet.ncard + 1 := by
  rw [bridge,SimpleGraph.edgeSet_fromEdgeSet]
  apply le_trans (Set.ncard_le_ncard Set.sdiff_subset)
  apply le_trans (Set.ncard_insert_le _ _)
  exact Nat.add_le_add_right (budget_union (Set.Subset.refl _)) _

theorem bridge_connected (s : G.Connected) (t : H.Connected) (a : V) (b : W) :
    (bridge G H a b).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨Sum.inl a,?_⟩
  let i : G →g bridge G H a b := ⟨Sum.inl,fun {_ _} => bridge_left H a b⟩
  let j : H →g bridge G H a b := ⟨Sum.inr,fun {_ _} => bridge_right G a b⟩
  rintro (x|y)
  · exact (s a x).map i
  · exact (bridge_link G H a b).reachable.trans ((t b y).map j)

end GracefulTreeLabelingAndDecompositions
