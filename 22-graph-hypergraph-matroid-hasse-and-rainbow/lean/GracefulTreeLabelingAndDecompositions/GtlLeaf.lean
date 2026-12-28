import GracefulTreeLabelingAndDecompositions.GtlBudget
import GracefulTreeLabelingAndDecompositions.GtlComplement

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V : Type} {G : SimpleGraph V} {m k : ℕ} {f : V → ℕ}

def addLeaf (G : SimpleGraph V) (a : V) : SimpleGraph (Option V) :=
  SimpleGraph.fromEdgeSet ((Sym2.map some '' G.edgeSet) ∪ {s(none,some a)})

def extend (f : V → ℕ) (m : ℕ) : Option V → ℕ
  | none => m+1
  | some x => f x

theorem old_edge {x y : V} (a : V) (h : G.Adj x y) :
    (addLeaf G a).Adj (some x) (some y) := by
  rw [addLeaf,SimpleGraph.fromEdgeSet_adj]
  exact ⟨Or.inl ⟨s(x,y),h,rfl⟩,fun e => h.ne (Option.some.inj e)⟩

theorem new_edge (G : SimpleGraph V) (a : V) : (addLeaf G a).Adj none (some a) := by
  rw [addLeaf,SimpleGraph.fromEdgeSet_adj]
  exact ⟨Or.inr rfl,by simp⟩

theorem leaf_count [Finite V] (a : V) :
    (addLeaf G a).edgeSet.ncard ≤ G.edgeSet.ncard + 1 := by
  rw [addLeaf,SimpleGraph.edgeSet_fromEdgeSet]
  exact (Set.ncard_le_ncard Set.sdiff_subset).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add Set.ncard_image_le (by simp)))

theorem leaf_graceful [Finite V] (h : IsGraceful G m f) {a : V} (z : f a = 0) :
    IsGraceful (addLeaf G a) (m+1) (extend f m) := by
  apply graceful_of_budget ((leaf_count a).trans (by rw [edge_budget h]))
  · rintro (_|x)
    · exact le_rfl
    · exact (h.bound x).trans (Nat.le_succ _)
  · rintro (_|x) (_|y) e
    · rfl
    · have := h.bound y
      simp only [extend] at e
      omega
    · have := h.bound x
      simp only [extend] at e
      omega
    · exact congrArg some (h.inj e)
  · intro d p q
    by_cases b : d ≤ m
    · obtain ⟨x,y,e,w⟩ := h.covers d p b
      exact ⟨some x,some y,old_edge a e,w⟩
    · exact ⟨none,some a,new_edge G a,by simp only [extend,gap]; omega⟩

end GracefulTreeLabelingAndDecompositions
