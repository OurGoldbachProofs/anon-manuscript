import Mathlib.Data.Fintype.Sum
import GracefulTreeLabelingAndDecompositions.GtlBudget

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
variable {m n : ℕ} {f : V → ℕ} {g : W → ℕ} {c : W → Fin 2}

abbrev Joint (V W : Type) (b : W) := Sum V {y : W // y ≠ b}

def rightLeg [DecidableEq W] (a : V) (b y : W) : Joint V W b :=
  if h : y = b then Sum.inl a else Sum.inr ⟨y,h⟩

theorem right_inj [DecidableEq W] (a : V) (b : W) : Function.Injective (rightLeg a b) := by
  intro x y e
  unfold rightLeg at e
  split_ifs at e <;> simp_all

def wedge [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W) (a : V) (b : W) :
    SimpleGraph (Joint V W b) :=
  SimpleGraph.fromEdgeSet ((Sym2.map Sum.inl '' G.edgeSet) ∪
    (Sym2.map (rightLeg a b) '' H.edgeSet))

variable [DecidableEq W]

theorem wedge_left (H : SimpleGraph W) (a : V) (b : W) {x y : V} (e : G.Adj x y) :
    (wedge G H a b).Adj (Sum.inl x) (Sum.inl y) := by
  rw [wedge,SimpleGraph.fromEdgeSet_adj]
  exact ⟨Or.inl ⟨s(x,y),e,rfl⟩,fun w => e.ne (Sum.inl.inj w)⟩

theorem wedge_right (G : SimpleGraph V) (a : V) (b : W) {x y : W} (e : H.Adj x y) :
    (wedge G H a b).Adj (rightLeg a b x) (rightLeg a b y) := by
  rw [wedge,SimpleGraph.fromEdgeSet_adj]
  exact ⟨Or.inr ⟨s(x,y),e,rfl⟩,(right_inj a b).ne e.ne⟩

theorem wedge_count [Fintype V] [Fintype W] (a : V) (b : W) :
    (wedge G H a b).edgeSet.ncard ≤ G.edgeSet.ncard + H.edgeSet.ncard := by
  rw [wedge,SimpleGraph.edgeSet_fromEdgeSet]
  exact budget_union Set.sdiff_subset

end GracefulTreeLabelingAndDecompositions
