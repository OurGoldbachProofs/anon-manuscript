import GracefulTreeLabelingAndDecompositions.GtlLeaf

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V : Type} {G : SimpleGraph V} {m k : ℕ} {f : V → ℕ}

theorem leaf_alpha [Finite V] (h : IsAlpha G m k f) {a : V} (z : f a = 0) :
    IsAlpha (addLeaf G a) (m+1) k (extend f m) where
  toIsGraceful := leaf_graceful h.toIsGraceful z
  cut := h.cut.trans (Nat.le_succ _)
  cross := by
    intro x y e
    rw [addLeaf,SimpleGraph.fromEdgeSet_adj] at e
    rcases e.1 with ⟨t,l,r⟩|r
    · induction t using Sym2.ind with
      | _ u v =>
        have d : G.Adj u v := l
        rw [Sym2.map_mk,Sym2.eq_iff] at r
        rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact h.cross d
        · exact h.cross d.symm
    · change s(x,y) = s(none,some a) at r
      have := h.cut
      rcases Sym2.eq_iff.mp r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp only [extend] <;> omega

theorem leaf_connected (h : G.Connected) (a : V) : (addLeaf G a).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  let i : G →g addLeaf G a := ⟨some,fun {_ _} => old_edge a⟩
  refine ⟨some a,?_⟩
  rintro (_|x)
  · exact (new_edge G a).symm.reachable
  · exact (h a x).map i

theorem leaf_tree [Fintype V] (h : G.IsTree) (a : V) : (addLeaf G a).IsTree := by
  have q := leaf_connected h.connected a
  have c := q.card_vert_le_card_edgeSet_add_one
  have r := leaf_count (G := G) a
  change Nat.card (addLeaf G a).edgeSet ≤ Nat.card G.edgeSet + 1 at r
  rw [SimpleGraph.isTree_iff_connected_and_card] at h ⊢
  rw [Nat.card_eq_fintype_card,Fintype.card_option] at c
  have x : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  have y : Nat.card (Option V) = Fintype.card V + 1 := by rw [Nat.card_eq_fintype_card,Fintype.card_option]
  rw [x] at h
  rw [y]
  exact ⟨q,by omega⟩

end GracefulTreeLabelingAndDecompositions
