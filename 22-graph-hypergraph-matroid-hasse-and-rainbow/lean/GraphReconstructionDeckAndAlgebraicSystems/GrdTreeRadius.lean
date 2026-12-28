import GraphReconstructionDeckAndAlgebraicSystems.GrdTreePeak
import GraphReconstructionDeckAndAlgebraicSystems.GrdTreeGeodesic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} {G H : SimpleGraph V} {p : Equiv.Perm V} {c a : V}

theorem treeRadius_two_shell (ht : G.IsTree) (hr : ∀ x, G.dist c x ≤ 2)
    {x : V} (hx : x ≠ c) (he : ¬G.Adj c x) {y : V} (hy : G.Adj x y) :
    G.Adj c y := by
  have h₁ := ht.connected.one_lt_dist_of_ne_of_not_adj hx.symm he
  have h₂ := ht.dist_eq_dist_add_one_of_adj c hy
  have h₃ := hr x
  have h₄ := hr y
  exact SimpleGraph.dist_eq_one_iff_adj.mp (by omega)

variable [Fintype V]

theorem treeRadiusTwo (hn : 3 ≤ Fintype.card V) (ht : G.IsTree)
    (hr : ∀ x, G.dist c x ≤ 2) : VertexReconstructible G := by
  classical
  apply treeTwoLayers hn ht (c := c)
  intro x hx he
  have reach (y) (hy : G.Adj x y) : (treeCut G c).Reachable x y :=
    SimpleGraph.Adj.reachable (show (treeCut G c).Adj x y from
      ⟨hx,fun h => he (h ▸ hy.symm),hy⟩)
  rw [valence_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  apply Finset.card_le_one.mpr
  intro y hy z hz
  rw [SimpleGraph.mem_neighborFinset] at hy hz
  exact treeCut_unique ht (treeRadius_two_shell ht hr hx he hy)
    (treeRadius_two_shell ht hr hx he hz) ((reach y hy).symm.trans (reach z hz))

theorem treeDiameterFour (hn : 3 ≤ Fintype.card V) (ht : G.IsTree)
    (hd : ∀ x y, G.dist x y ≤ 4) : VertexReconstructible G := by
  obtain ⟨_,hr⟩ := treeCenter ht 2 hd
  exact treeRadiusTwo hn ht hr

end GraphReconstructionDeckAndAlgebraicSystems
