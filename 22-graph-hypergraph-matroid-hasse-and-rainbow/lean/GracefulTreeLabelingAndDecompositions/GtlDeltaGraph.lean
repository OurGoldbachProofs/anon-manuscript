import GracefulTreeLabelingAndDecompositions.GtlDeltaGrid

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
variable {m n : ℕ} {f : V → ℕ} {g : W → ℕ} {c : W → Fin 2}

-- A host edge chooses the same attachment vertex in both incident copies.
def delta (G : SimpleGraph V) (H : SimpleGraph W) (a : Sym2 V → W) : SimpleGraph (V × W) :=
  SimpleGraph.fromEdgeSet
    ((fun e => Sym2.map (fun x => (x,a e)) e) '' G.edgeSet ∪
      (fun p : V × Sym2 W => Sym2.map (Prod.mk p.1) p.2) '' (Set.univ ×ˢ H.edgeSet))

theorem delta_horizontal (H : SimpleGraph W) (a : Sym2 V → W) {x y : V} (e : G.Adj x y) :
    (delta G H a).Adj (x,a s(x,y)) (y,a s(x,y)) := by
  rw [delta,SimpleGraph.fromEdgeSet_adj]
  exact ⟨Or.inl ⟨s(x,y),e,rfl⟩,fun h => e.ne (congrArg Prod.fst h)⟩

theorem delta_vertical (G : SimpleGraph V) (a : Sym2 V → W) (x : V) {u v : W}
    (e : H.Adj u v) : (delta G H a).Adj (x,u) (x,v) := by
  rw [delta,SimpleGraph.fromEdgeSet_adj]
  exact ⟨Or.inr ⟨(x,s(u,v)),⟨Set.mem_univ _,e⟩,rfl⟩,fun h => e.ne (congrArg Prod.snd h)⟩

theorem delta_count [Fintype V] [Finite W] (a : Sym2 V → W) :
    (delta G H a).edgeSet.ncard ≤ G.edgeSet.ncard + Fintype.card V * H.edgeSet.ncard := by
  unfold delta
  rw [SimpleGraph.edgeSet_fromEdgeSet]
  apply le_trans (budget_union Set.sdiff_subset)
  rw [Set.ncard_prod,Set.ncard_univ,Nat.card_eq_fintype_card]

end GracefulTreeLabelingAndDecompositions
