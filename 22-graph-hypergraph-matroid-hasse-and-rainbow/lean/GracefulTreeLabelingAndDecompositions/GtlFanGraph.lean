import GracefulTreeLabelingAndDecompositions.GtlDeltaCover

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
variable {m n : ℕ} {f : V → ℕ} {g : W → ℕ} {c : W → Fin 2}

-- A new apex and d disjoint copies of a rooted graph.
def bouquet (H : SimpleGraph W) (a : W) (d : ℕ) : SimpleGraph (Option (Fin d × W)) :=
  SimpleGraph.fromEdgeSet
    ((fun i => s(none,some (i,a))) '' Set.univ ∪
     (fun p : Fin d × Sym2 W => Sym2.map (fun x => some (p.1,x)) p.2) ''
       (Set.univ ×ˢ H.edgeSet))

theorem bouquet_spoke (H : SimpleGraph W) (a : W) {d : ℕ} (i : Fin d) :
    (bouquet H a d).Adj none (some (i,a)) := by
  rw [bouquet,SimpleGraph.fromEdgeSet_adj]
  exact ⟨Or.inl ⟨i,Set.mem_univ _,rfl⟩,by simp⟩

theorem bouquet_inner (a : W) {d : ℕ} (i : Fin d) {x y : W} (e : H.Adj x y) :
    (bouquet H a d).Adj (some (i,x)) (some (i,y)) := by
  rw [bouquet,SimpleGraph.fromEdgeSet_adj]
  exact ⟨Or.inr ⟨(i,s(x,y)),⟨Set.mem_univ _,e⟩,rfl⟩,
    fun h => e.ne (congrArg Prod.snd (Option.some.inj h))⟩

theorem bouquet_count [Finite W] (a : W) (d : ℕ) :
    (bouquet H a d).edgeSet.ncard ≤ d + d * H.edgeSet.ncard := by
  rw [bouquet,SimpleGraph.edgeSet_fromEdgeSet]
  apply le_trans (budget_union Set.sdiff_subset)
  rw [Set.ncard_prod,Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fin]

theorem bouquet_connected (a : W) (d : ℕ) (e : H.Connected) : (bouquet H a d).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨none,?_⟩
  rintro (_|⟨i,x⟩)
  · exact SimpleGraph.Reachable.refl _
  · let j : H →g bouquet H a d := ⟨fun y => some (i,y),fun {_ _} => bouquet_inner a i⟩
    exact (bouquet_spoke H a i).reachable.trans ((e a x).map j)

end GracefulTreeLabelingAndDecompositions
