import GraphReconstructionDeckAndAlgebraicSystems.GrdEdgeInversion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] [DecidableEq V]

-- For an inspection set with exactly m edges, the only invisible term is its top coefficient.
theorem edgeSlice_gap {A B S T : EdgeFamily V} (h : edgePile A = edgePile B)
    (hs : S.card = A.card) (ht : T ⊆ S) :
    edgeSlices A S T - edgeSlices B S T =
      (-1 : ℤ)^(S \ T).card * (edgeHits A S - edgeHits B S) := by
  rw [edgeSlices_invert ht, edgeSlices_invert ht, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single_of_mem (S \ T) (Finset.mem_powerset_self _)]
  · rw [Finset.union_sdiff_of_subset ht, mul_sub]
  · intro R hr hn
    have hu : T ∪ R ⊆ S :=
      Finset.union_subset ht ((Finset.mem_powerset.mp hr).trans Finset.sdiff_subset)
    have hl : (T ∪ R).card < A.card := by
      rw [← hs]
      apply Finset.card_lt_card
      refine ⟨hu, fun hb => hn (Finset.Subset.antisymm (Finset.mem_powerset.mp hr) ?_)⟩
      intro x hx
      obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hx
      exact (Finset.mem_union.mp (hb h₁)).resolve_left h₂
    rw [edgeHits_eq h hl, sub_self]

def edgeAutCount (A : EdgeFamily V) : ℕ :=
  (Finset.univ.filter fun p : Equiv.Perm V => edgeMove p A = A).card

theorem edgeAutCount_pos (A : EdgeFamily V) : 0 < edgeAutCount A := by
  exact Finset.card_pos.mpr ⟨Equiv.refl V, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, edgeMove_refl _⟩⟩

theorem edgeFull_hits (A : EdgeFamily V) : edgeHits A A = edgeAutCount A := by
  have E (p : Equiv.Perm V) : A ⊆ edgeMove p A ↔ edgeMove p A = A := by
    constructor
    · exact fun h => (Finset.eq_of_subset_of_card_le h (edgeMove_size p A).le).symm
    · intro h
      rw [h]
  simp only [edgeHits, edgeHit, E, Finset.sum_boole, edgeAutCount]

theorem edgeRival_hits {G H : SimpleGraph V} (h : SameEDeck G H)
    (hn : ¬ Nonempty (G ≃g H)) : edgeHits (edgeFamily H) (edgeFamily G) = 0 := by
  apply Finset.sum_eq_zero
  intro p _
  refine ite_eq_right (fun hle => ?_)
  have he := Finset.eq_of_subset_of_card_le hle
    ((edgeMove_size p _).trans (edgeDeck_size h).symm).le
  obtain ⟨f⟩ := (edgeFamily_iso_iff H G).mpr ⟨p, he.symm⟩
  exact hn ⟨f.symm⟩

theorem edgeParity {G H : SimpleGraph V} (h : SameEDeck G H)
    (hn : ¬ Nonempty (G ≃g H)) {T : EdgeFamily V} (ht : T ⊆ edgeFamily G) :
    edgeSlices (edgeFamily G) (edgeFamily G) T - edgeSlices (edgeFamily H) (edgeFamily G) T =
      (-1 : ℤ)^(edgeFamily G \ T).card * (edgeAutCount (edgeFamily G) : ℤ) := by
  rw [edgeSlice_gap h rfl ht, edgeRival_hits h hn, sub_zero, edgeFull_hits]

end GraphReconstructionDeckAndAlgebraicSystems
