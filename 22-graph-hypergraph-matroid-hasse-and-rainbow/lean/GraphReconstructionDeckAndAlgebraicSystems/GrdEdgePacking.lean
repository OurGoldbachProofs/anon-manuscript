import GraphReconstructionDeckAndAlgebraicSystems.GrdEdgeParity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] [DecidableEq V]

theorem edgeSlices_zero {A S T : EdgeFamily V}
    (h : ∀ p : Equiv.Perm V, edgeMove p A ∩ S ≠ T) : edgeSlices A S T = 0 := by
  simp [edgeSlices, edgeSlice, h]

-- Every exact overlap must be realized by one of the rival graphs.
theorem edgeAlternative {G H : SimpleGraph V} (h : SameEDeck G H)
    (hn : ¬ Nonempty (G ≃g H)) {T : EdgeFamily V} (ht : T ⊆ edgeFamily G) :
    (∃ p : Equiv.Perm V, edgeMove p (edgeFamily G) ∩ edgeFamily G = T) ∨
    (∃ p : Equiv.Perm V, edgeMove p (edgeFamily H) ∩ edgeFamily G = T) := by
  by_contra! hbad
  have he := edgeParity h hn ht
  rw [edgeSlices_zero hbad.1, edgeSlices_zero hbad.2, sub_zero] at he
  have ha : (edgeAutCount (edgeFamily G) : ℤ) ≠ 0 := by
    exact_mod_cast (edgeAutCount_pos _).ne'
  exact (mul_ne_zero (pow_ne_zero _ (by decide)) ha) he.symm

omit [DecidableEq V] in
theorem edgeMove_sub_top (G : SimpleGraph V) (p : Equiv.Perm V) :
    edgeMove p (edgeFamily G) ⊆ edgeFamily (⊤ : SimpleGraph V) := by
  intro e he
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp he
  induction a using Sym2.ind with
  | _ v w =>
    change s(p v,p w) ∈ _
    rw [edgeFamily_adj, SimpleGraph.top_adj]
    exact p.injective.ne ((edgeFamily_adj _ _ _).mp ha).ne

omit [DecidableEq V] in
theorem edgeFamily_eq (G : SimpleGraph V) [Fintype G.edgeSet] :
    edgeFamily G = G.edgeFinset := by
  ext e
  induction e using Sym2.ind with
  | _ a b => rw [edgeFamily_adj, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]

theorem edgePackingBound {A B : SimpleGraph V} (p : Equiv.Perm V)
    (h : edgeMove p (edgeFamily A) ∩ edgeFamily B = ∅) :
    (edgeFamily A).card + (edgeFamily B).card ≤ (Fintype.card V).choose 2 := by
  have hs := Finset.card_le_card (Finset.union_subset (edgeMove_sub_top A p)
    (edgeMove_sub_top B (Equiv.refl _)))
  rw [edgeMove_refl] at hs
  have htop : (edgeFamily (⊤ : SimpleGraph V)).card = (Fintype.card V).choose 2 := by
    rw [edgeFamily_eq, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  have hc := Finset.card_union_add_card_inter (edgeMove p (edgeFamily A)) (edgeFamily B)
  rw [h, Finset.card_empty, edgeMove_size] at hc
  omega

theorem edgeLovasz (G : SimpleGraph V)
    (hd : (Fintype.card V).choose 2 < 2 * (edgeFamily G).card) : EdgeReconstructible G := by
  intro H h
  by_contra hn
  have hc := edgeDeck_size h
  rcases edgeAlternative h hn (Finset.empty_subset _) with ⟨p,hp⟩ | ⟨p,hp⟩
  · have hb := edgePackingBound p hp
    omega
  · have hb := edgePackingBound p hp
    omega

end GraphReconstructionDeckAndAlgebraicSystems
