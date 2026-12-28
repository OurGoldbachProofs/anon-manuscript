import GraphReconstructionDeckAndAlgebraicSystems.GrdCopies
import GraphReconstructionDeckAndAlgebraicSystems.GrdEdgeLabels

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V]
variable {W : I → Type} (F : ∀ i, SimpleGraph (W i)) (G : SimpleGraph V)

abbrev AssignCopies (T : I → Finset V) :=
  ∀ i, copyGraphs (F i) (G.induce (T i : Set V)) false

noncomputable def coveredEdges (T : I → Finset V) (c : AssignCopies F G T) : EdgeFamily V :=
  Finset.univ.biUnion fun i =>
    edgeFamily ((c i).val.map (Function.Embedding.subtype (fun x => x ∈ T i)))

theorem coveredEdges_subset (T : I → Finset V) (c : AssignCopies F G T) :
    coveredEdges F G T c ⊆ edgeFamily G := by
  classical
  apply Finset.biUnion_subset_iff_forall_subset.mpr
  intro i _
  have hi : (c i).val.map (Function.Embedding.subtype (fun x => x ∈ T i)) ≤ G :=
    SimpleGraph.map_le_iff_le_comap.mpr (c i).property.2.1
  intro e he
  induction e using Sym2.ind with
  | _ a b => exact (edgeFamily_adj G a b).mpr (hi ((edgeFamily_adj _ _ _).mp he))


noncomputable def coverNumber [DecidableEq I] (R : EdgeFamily V) : ℕ :=
  ∑ T : I → Finset V, if Finset.univ.biUnion T = Finset.univ then
    Nat.card {c : AssignCopies F G T // coveredEdges F G T c = R} else 0

theorem edgeCoverPartition (T : I → Finset V) :
    (∑ R ∈ (edgeFamily G).powerset,
      Nat.card {c : AssignCopies F G T // coveredEdges F G T c = R}) =
        ∏ i, copiesOn (F i) false G (T i) := by
  classical
  have : Finite (AssignCopies F G T) := by unfold AssignCopies copyGraphs; infer_instance
  let := Fintype.ofFinite (AssignCopies F G T)
  have ht := Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := (edgeFamily G).powerset) (g := coveredEdges F G T)
    (fun c _ => Finset.mem_powerset.mpr (coveredEdges_subset F G T c)) (fun _ => 1 : _ → ℕ)
  have eq : Nat.card (AssignCopies F G T) = ∏ i, copiesOn (F i) false G (T i) :=
    Nat.card_pi
  rw [← eq]
  simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] using ht

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
variable {W : I → Type} (F : ∀ i, SimpleGraph (W i))

theorem spanningCoverSum (G : SimpleGraph V) :
    (∑ R ∈ (edgeFamily G).powerset, coverNumber F G R) =
    coverWeight (fun i => copiesOn (F i) false) G Finset.univ := by
  unfold coverNumber coverWeight
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T _
  by_cases e : Finset.univ.biUnion T = Finset.univ
  · simpa only [e, ↓reduceIte] using edgeCoverPartition F G T
  · simp [e]

theorem kocaySpanning [∀ i, Fintype (W i)] (small : ∀ i, Fintype.card (W i) < Fintype.card V)
    {G H : SimpleGraph V} (h : SameVDeck G H) :
    (∑ R ∈ (edgeFamily G).powerset, coverNumber F G R) =
      ∑ R ∈ (edgeFamily H).powerset, coverNumber F H R := by
  rw [spanningCoverSum, spanningCoverSum]
  exact kocaySubgraphs F small h false

end GraphReconstructionDeckAndAlgebraicSystems
