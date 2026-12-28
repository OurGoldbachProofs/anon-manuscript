import GraphReconstructionDeckAndAlgebraicSystems.GrdTreeArmMirror
import GraphReconstructionDeckAndAlgebraicSystems.GrdTreePieces
import GraphReconstructionDeckAndAlgebraicSystems.GrdTreeLocalCounts

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {a b : V}

omit [Fintype V] in
theorem treeDeckSwap (h : SameVDeck G H) : SameVDeck H G := by
  obtain ⟨q,hq⟩ := h
  exact ⟨q.symm,fun a => cardSymm (by simpa using hq (q.symm a))⟩

theorem treeDiamLe (ht : G.IsTree) (hu : H.IsTree) (h : SameVDeck G H)
    (hl : treeD G + 1 < Fintype.card V) : treeD G ≤ treeD H := by
  classical
  obtain ⟨x,y,hxy⟩ := treeD_attain ht
  have hp : treePairs G (treeD G) ≠ 0 := by
    apply Nat.ne_of_gt
    apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    refine ⟨x, Finset.mem_univ _, ?_⟩
    apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    exact ⟨y,Finset.mem_univ _,by simp [hxy]⟩
  rw [treePairRecovery ht hu h hl] at hp
  obtain ⟨u,_,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  obtain ⟨v,_,he'⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  have e : H.dist u v = treeD G := by
    by_contra hne
    exact he' (ite_eq_right hne)
  exact e ▸ treeBound H u v

theorem treeGoodMove (ht : G.IsTree) (hu : H.IsTree) (hd : treeD G = treeD H)
    (h : CardIso G H a b) (hv : valence G a = 1) (hg : treeGood G a) :
    treeGood H b := by
  obtain ⟨x,y,hx,hy,he⟩ := hg
  obtain ⟨p,rfl,hp⟩ := h
  exact ⟨p x,p y,p.injective.ne hx,p.injective.ne hy,
    (treeMetricCard ht hu hv hp hx hy).symm.trans (he.trans hd)⟩

theorem treeBadTransfer (hn : 3 ≤ Fintype.card V) (ht : G.IsTree) (hu : H.IsTree)
    (hd : treeD G = treeD H) (h₅ : 5 ≤ treeD G) (hs : SameVDeck G H)
    (hm : treeMandatory G) : treeMandatory H := by
  obtain ⟨x,hx⟩ := hm
  obtain ⟨p,hp⟩ := hs
  have hv := treeE_tip ht h₅ (treeBadValue ht hx)
  have hw := (deletedDegree hn ⟨p,hp⟩ (hp x)).symm.trans hv
  exact ⟨p x, fun e => hx (treeGoodMove hu ht hd.symm (cardSymm (hp x)) hw e)⟩

theorem treeActiveCard (ht : G.IsTree) (hu : H.IsTree) (hd : treeD G = treeD H)
    (h : CardIso G H a b) (ha : (treeParts G).active a) :
    ∃ p : Equiv.Perm V, p a = b ∧
      (∀ x, x ≠ a → treeE G x = treeE H (p x)) ∧
      (∀ x y, x ≠ a → y ≠ a → G.dist x y = H.dist (p x) (p y)) := by
  obtain ⟨p,rfl,hp⟩ := h
  obtain ⟨hv,z,w,hz,hw,he⟩ := ha
  have move := fun {x y : V} (hx : x ≠ a) (hy : y ≠ a) => treeMetricCard ht hu hv hp hx hy
  have he' := (move hz hw).symm.trans (he.trans hd)
  refine ⟨p,rfl,?_,fun _ _ hx hy => move hx hy⟩
  intro x hx
  rw [treeE_diam ht he,treeE_diam hu he',move hx hz,move hx hw]

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] {G H : SimpleGraph V}

theorem treeManyParts (hn : 3 ≤ Fintype.card V) (ht : G.IsTree) (hu : H.IsTree)
    (h₅ : 5 ≤ treeD G) (hd : treeD G = treeD H) (hs : SameVDeck G H)
    (mg : treeMulti G) (mh : treeMulti H) : Nonempty (G ≃g H) := by
  classical
  have h₅' : 5 ≤ treeD H := by omega
  have hm : treeMandatory G ↔ treeMandatory H :=
    ⟨treeBadTransfer hn ht hu hd h₅ hs, treeBadTransfer hn hu ht hd.symm h₅' (treeDeckSwap hs)⟩
  obtain ⟨q,hq⟩ := hs
  have eq (v) : (treeParts G).active v ↔ (treeParts H).active (q v) := by
    have h := deletedDegree hn ⟨q,hq⟩ (hq v)
    exact ⟨fun e => ⟨h.symm.trans e.1,treeGoodMove ht hu hd (hq v) e.1 e.2⟩,
      fun e => ⟨h.trans e.1,treeGoodMove hu ht hd.symm (cardSymm (hq v)) e.1 e.2⟩⟩
  have ev := TreePieces.cancel (treeValid ht) (treeValid hu) hd mg mh
    (by
      intro X hx Y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
      · exact treeLocalActive ht ht h₅ rfl Iff.rfl
      · exact treeLocalActive ht hu h₅ hd hm
      · exact treeLocalActive hu ht h₅' hd.symm hm.symm
      · exact treeLocalActive hu hu h₅' rfl Iff.rfl)
    q eq (fun a => treeActiveCard ht hu hd (hq a))
  obtain ⟨p,hp⟩ := TreePieces.glue (treeValid ht) (treeValid hu) hd ev
  refine ⟨⟨p,?_⟩⟩
  intro x y
  change H.Adj (p x) (p y) ↔ G.Adj x y
  have he : G.dist x y = H.dist (p x) (p y) := hp x y
  rw [← SimpleGraph.dist_eq_one_iff_adj,← SimpleGraph.dist_eq_one_iff_adj,he]

theorem treeAtLimit (hn : 3 ≤ Fintype.card V) (ht : G.IsTree)
    (h : ¬ treeD G + 1 < Fintype.card V) : VertexReconstructible G := by
  obtain ⟨x,y,he⟩ := treeD_attain ht
  exact treeLongDiameter hn ht ⟨x,y,by omega⟩

-- Kelly's tree theorem. The competing graph need not be assumed to be a tree.
theorem treeReconstruction (hn : 3 ≤ Fintype.card V) (ht : G.IsTree) :
    VertexReconstructible G := by
  by_cases h₅ : 5 ≤ treeD G
  · by_cases hl : treeD G + 1 < Fintype.card V
    · intro H hs
      have hu := (treeRecognizable hn hs).mp ht
      have hs' := treeDeckSwap hs
      by_cases hl' : treeD H + 1 < Fintype.card V
      · have hd := le_antisymm (treeDiamLe ht hu hs hl) (treeDiamLe hu ht hs' hl')
        by_cases mg : treeMulti G
        · by_cases mh : treeMulti H
          · exact treeManyParts hn ht hu h₅ hd hs mg mh
          exact (treeOnePart hn hu ht (by omega) hl' hs' mh).map fun p => p.symm
        exact treeOnePart hn ht hu h₅ hl hs mg
      exact (treeAtLimit hn hu hl' _ hs').map fun p => p.symm
    exact treeAtLimit hn ht hl
  exact treeDiameterFour hn ht (fun x y => (treeBound G x y).trans (by omega))

end GraphReconstructionDeckAndAlgebraicSystems
