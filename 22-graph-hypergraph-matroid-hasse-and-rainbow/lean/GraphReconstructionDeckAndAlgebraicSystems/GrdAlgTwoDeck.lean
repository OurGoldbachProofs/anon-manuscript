import GraphReconstructionDeckAndAlgebraicSystems.GrdAlgSmallEdges

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] [DecidableEq V]

-- Each two-point induced card is completely specified by its adjacency bit.
-- Index by edges of the complete graph, hence no diagonal or double counting.
noncomputable def algTwoDeck (G : SimpleGraph V) : Multiset Bool :=
  (edgeFamily (⊤ : SimpleGraph V)).val.map fun e => decide (e ∈ edgeFamily G)

theorem algTwoDeckFormula (G : SimpleGraph V) :
    algTwoDeck G = Multiset.replicate (edgeFamily G).card true +
      Multiset.replicate ((Fintype.card V).choose 2 - (edgeFamily G).card) false := by
  let U := edgeFamily (⊤ : SimpleGraph V)
  let S := edgeFamily G
  have h : S ⊆ U := by
    intro e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [S, U, edgeFamily_adj, SimpleGraph.top_adj]
      exact fun he => he.ne
  have hu : U.card = (Fintype.card V).choose 2 := by
    unfold U edgeFamily
    convert SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := V)
  have splitU : U.val = S.val + (U \ S).val := by
    change U.val = (S.disjUnion (U \ S) Finset.disjoint_sdiff).val
    rw [Finset.disjUnion_eq_union, Finset.union_sdiff_of_subset h]
  change U.val.map (fun e => decide (e ∈ S)) = Multiset.replicate S.card true +
    Multiset.replicate ((Fintype.card V).choose 2 - S.card) false
  rw [splitU, Multiset.map_add, ← hu, ← Finset.card_sdiff_of_subset h]
  congr 1
  · rw [show S.card = S.val.card from rfl, ← Multiset.map_const' S.val]
    exact Multiset.map_congr rfl fun _ he => decide_eq_true he
  · rw [show (U \ S).card = (U \ S).val.card from rfl, ← Multiset.map_const' (U \ S).val]
    exact Multiset.map_congr rfl fun _ he => decide_eq_false (Finset.mem_sdiff.mp he).2

theorem algTwoDeckIff (G H : SimpleGraph V) :
    algTwoDeck G = algTwoDeck H ↔ (edgeFamily G).card = (edgeFamily H).card := by
  rw [algTwoDeckFormula, algTwoDeckFormula]
  constructor
  · intro h
    simpa [Multiset.count_replicate] using congrArg (Multiset.count true) h
  intro h
  rw [h]

theorem algTwoDeckWall :
    algTwoDeck algDoubleGraph = algTwoDeck algWedgeGraph ∧
    ¬ Nonempty (algDoubleGraph ≃g algWedgeGraph) :=
  ⟨(algTwoDeckIff _ _).mpr (algTwoEdgeWall.1.trans algTwoEdgeWall.2.1.symm),
    algTwoEdgeWall.2.2.2⟩

end GraphReconstructionDeckAndAlgebraicSystems
