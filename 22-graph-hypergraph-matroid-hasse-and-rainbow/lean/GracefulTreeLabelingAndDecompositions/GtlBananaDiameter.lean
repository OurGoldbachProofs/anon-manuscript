import GracefulTreeLabelingAndDecompositions.GtlSixDiameter
import GracefulTreeLabelingAndDecompositions.GtlSymmetricStars

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

theorem leaf_two_deep (n : ℕ) :
    TwoDeep (SimpleGraph.starGraph (0 : Fin (n+3))) (Fin.last (n+2)) := by
  have l : Fin.last (n+2) ≠ 0 := by simp
  have e : (SimpleGraph.starGraph (0 : Fin (n+3))).Adj (Fin.last (n+2)) 0 :=
    SimpleGraph.starGraph_adj.mpr ⟨l,Or.inr rfl⟩
  constructor
  · intro x
    by_cases z : x = 0
    · subst x
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr e]
      decide
    have p : (SimpleGraph.starGraph (0 : Fin (n+3))).Adj 0 x :=
      SimpleGraph.starGraph_adj.mpr ⟨Ne.symm z,Or.inl rfl⟩
    have q := e.reachable.dist_triangle_left x
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr e,SimpleGraph.dist_eq_one_iff_adj.mpr p] at q
    exact q
  · refine ⟨⟨1,by omega⟩,?_,?_⟩
    · simp only [ne_eq,Fin.ext_iff,Fin.val_last]
      omega
    · rw [SimpleGraph.starGraph_adj]
      simp [l]

theorem banana_diameter_six (m n : ℕ) :
    (banana (m+1) (n+1)).IsTree ∧ (banana (m+1) (n+1)).diam = 6 ∧
      ∃ u, IsGraceful (banana (m+1) (n+1)) ((m+2)*(n+3)) u ∧ u none = 0 :=
  diameter_six_family (SimpleGraph.isTree_starGraph _)
    (fin_star (n+2)).toIsGraceful.complemented (a := Fin.last (n+2)) (Nat.sub_self _)
    (leaf_two_deep n) m

end GracefulTreeLabelingAndDecompositions
