import GraphReconstructionDeckAndAlgebraicSystems.GrdEdgeLeafFan

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

theorem edgeLeafFan_split (G : SimpleGraph V) (x : V) :
    edgeFamily (edgeLeafFan G x W) =
      (edgeFamily G).map Function.Embedding.inl.sym2Map ∪ Finset.univ.map (edgeLeafPair x W) := by
  ext e
  constructor
  · induction e using Sym2.ind with
    | _ a b =>
      rw [edgeFamily_adj, Finset.mem_union]
      rcases a with a|a <;> rcases b with b|b
      · exact fun ha => .inl (Finset.mem_map.mpr ⟨s(a,b), (edgeFamily_adj G _ _).mpr ha, rfl⟩)
      · change a = x → _
        rintro rfl
        exact .inr (Finset.mem_map.mpr ⟨b,Finset.mem_univ _,rfl⟩)
      · change b = x → _
        rintro rfl
        exact .inr (Finset.mem_map.mpr ⟨a,Finset.mem_univ _,Sym2.eq_swap⟩)
      · exact False.elim
  · intro he
    rcases Finset.mem_union.mp he with h|h
    · obtain ⟨e,ha,rfl⟩ := Finset.mem_map.mp h
      induction e using Sym2.ind with
      | _ a b =>
        exact (edgeFamily_adj (edgeLeafFan G x W) (.inl a) (.inl b)).mpr
          ((edgeFamily_adj G _ _).mp ha)
    · obtain ⟨w,_,rfl⟩ := Finset.mem_map.mp h
      exact (edgeFamily_adj (edgeLeafFan G x W) (.inl x) (.inr w)).mpr rfl

theorem edgeLeafFan_count (G : SimpleGraph V) (x : V) :
    (edgeFamily (edgeLeafFan G x W)).card = (edgeFamily G).card + Fintype.card W := by
  rw [edgeLeafFan_split, Finset.card_union_of_disjoint, Finset.card_map,
    Finset.card_map, Finset.card_univ]
  apply Finset.disjoint_left.mpr
  intro e he h
  obtain ⟨w,_,rfl⟩ := Finset.mem_map.mp h
  obtain ⟨e,_,hh⟩ := Finset.mem_map.mp he
  induction e using Sym2.ind with
  | _ a b =>
    change s(Sum.inl a,Sum.inl b) = s(Sum.inl x,Sum.inr w) at hh
    simp at hh

omit [Fintype W] [DecidableEq W] in
theorem edgeFamily_bound (G : SimpleGraph V) :
    (edgeFamily G).card ≤ (Fintype.card V).choose 2 := by
  have h := edgeMove_sub_top G (Equiv.refl _)
  rw [edgeMove_refl, edgeFamily_eq (⊤ : SimpleGraph V)] at h
  exact (Finset.card_le_card h).trans_eq SimpleGraph.card_edgeFinset_top_eq_card_choose_two

end GraphReconstructionDeckAndAlgebraicSystems
