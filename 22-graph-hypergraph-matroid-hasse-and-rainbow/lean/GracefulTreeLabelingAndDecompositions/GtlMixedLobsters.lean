import GracefulTreeLabelingAndDecompositions.GtlSymmetricStars

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

-- A path of equal stars with an independent choice of the two matching
-- vertices for each link. Consecutive links need not use the same vertex.
def starChain (m n : ℕ) (a : Sym2 (Fin (m+1)) → Fin (n+2)) :=
  delta (SimpleGraph.pathGraph (m+1)) (SimpleGraph.starGraph (0 : Fin (n+2))) a

theorem mixed_socket_lobster (m n : ℕ) (a : Sym2 (Fin (m+1)) → Fin (n+2)) :
    Graceful (starChain m n a) (m+(m+1)*(n+1)) := by
  obtain ⟨c⟩ := hub_color n
  exact ⟨_,generalized_delta (path_alpha m).toIsGraceful (fin_star (n+1)).toIsGraceful
    (Fintype.card_fin _) c a⟩

theorem star_chain_connected (m n : ℕ) (a : Sym2 (Fin (m+1)) → Fin (n+2)) :
    (starChain m n a).Connected := by
  let K := starChain m n a
  have within (x : Fin (m+1)) (v : Fin (n+2)) : K.Reachable (x,0) (x,v) := by
    by_cases e : 0 = v
    · subst v
      exact SimpleGraph.Reachable.refl _
    · exact (delta_vertical _ _ x (SimpleGraph.starGraph_adj.mpr ⟨e,Or.inl rfl⟩)).reachable
  have across (i : ℕ) (p : i ≤ m) : K.Reachable (0,0) (⟨i,by omega⟩,0) := by
    induction i with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ i ih =>
      let x : Fin (m+1) := ⟨i,by omega⟩
      let y : Fin (m+1) := ⟨i+1,by omega⟩
      have e : (SimpleGraph.pathGraph (m+1)).Adj x y := SimpleGraph.pathGraph_adj.mpr (.inl rfl)
      have h := (delta_horizontal (SimpleGraph.starGraph (0 : Fin (n+2))) a e).reachable
      exact ((ih (by omega)).trans (within x _)).trans (h.trans (within y _).symm)
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  exact ⟨(0,0),fun ⟨x,y⟩ => (across x (by omega)).trans (within x y)⟩

theorem star_chain_tree (m n : ℕ) (a : Sym2 (Fin (m+1)) → Fin (n+2)) :
    (starChain m n a).IsTree := by
  obtain ⟨_,g⟩ := mixed_socket_lobster m n a
  exact g.tree (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]; ring)
    (star_chain_connected m n a)

end GracefulTreeLabelingAndDecompositions
