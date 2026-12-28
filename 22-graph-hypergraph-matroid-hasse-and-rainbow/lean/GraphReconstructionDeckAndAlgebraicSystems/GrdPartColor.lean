import GraphReconstructionDeckAndAlgebraicSystems.GrdOrdered

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] {G : SimpleGraph V}
variable {T : I → Finset V}

theorem uniquePart (h : OrderedParts G I T) (v : V) : ∃! i, v ∈ T i := by
  let m (x : V) := Finset.univ.filter fun i => x ∈ T i
  have full (x : V) : 1 ≤ (m x).card := by
    have hx : x ∈ Finset.univ.biUnion T := h.1.symm ▸ Finset.mem_univ x
    obtain ⟨i, hi, e⟩ := Finset.mem_biUnion.mp hx
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, e⟩⟩
  have eq : (∑ x : V, (1 : ℕ)) = ∑ x, (m x).card := by
    simp only [m, Finset.card_filter]
    rw [Finset.sum_comm]
    simpa [Finset.sum_boole] using h.2.1.symm
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp
    (((Finset.sum_eq_sum_iff_of_le (fun x _ => full x)).mp eq v (Finset.mem_univ v)).symm)
  have e (i : I) : v ∈ T i ↔ i = a := by
    have ht : i ∈ m v ↔ i = a := by rw [ha, Finset.mem_singleton]
    simpa [m] using ht
  exact ⟨a, (e a).mpr rfl, fun i => (e i).mp⟩

def GoodPaint (G : SimpleGraph V) (c : V → I) : Prop :=
  ∀ a b, G.Adj a b → c a ≠ c b

noncomputable def partColor (h : OrderedParts G I T) : V → I :=
  fun v => Classical.choose (uniquePart h v)

theorem partColor_eq (h : OrderedParts G I T) (v : V) (i : I) :
    partColor h v = i ↔ v ∈ T i := by
  have t := Classical.choose_spec (uniquePart h v)
  exact ⟨fun e => e ▸ t.1, fun hi => (t.2 _ hi).symm⟩

theorem partSurjective (h : OrderedParts G I T) : Function.Surjective (partColor h) := by
  intro i
  obtain ⟨v, hv⟩ := (h.2.2 i).1
  exact ⟨v, (partColor_eq h v i).mpr hv⟩

theorem partValid (h : OrderedParts G I T) : GoodPaint G (partColor h) := by
  intro a b e he
  exact (h.2.2 (partColor h b)).2 _ ((partColor_eq h _ _).mp he) _
    ((partColor_eq h _ _).mp rfl) e

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
variable (G : SimpleGraph V)

def paintFibers (c : V → I) (i : I) : Finset V := Finset.univ.filter fun v => c v = i

theorem fiberParts (c : V → I) (h : GoodPaint G c ∧ Function.Surjective c) :
    OrderedParts G I (paintFibers c) := by
  refine ⟨?_, ?_, ?_⟩
  · ext a
    simp [paintFibers]
  · simpa [paintFibers] using
      (Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ c)
  · intro i
    obtain ⟨v, hv⟩ := h.2 i
    refine ⟨⟨v, by simp [paintFibers, hv]⟩, ?_⟩
    intro a ha b hb e
    exact h.1 _ _ e ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)

noncomputable def paintEquiv :
    {c : V → I // GoodPaint G c ∧ Function.Surjective c} ≃ {T // OrderedParts G I T} where
  toFun c := ⟨paintFibers c.val, fiberParts G _ c.property⟩
  invFun T := ⟨partColor T.property, partValid T.property, partSurjective T.property⟩
  left_inv c := by
    apply Subtype.ext
    funext v
    exact (partColor_eq (fiberParts G _ c.property) v (c.val v)).mpr (by simp [paintFibers])
  right_inv T := by
    apply Subtype.ext
    funext i
    ext v
    simp [paintFibers, partColor_eq]

noncomputable def ontoPaint (G : SimpleGraph V) (I : Type) : ℕ :=
  Nat.card {c : V → I // GoodPaint G c ∧ Function.Surjective c}

theorem ontoRecovery {G H : SimpleGraph V} (hn : 3 ≤ Fintype.card V) (h : SameVDeck G H)
    (I : Type) [Fintype I] : ontoPaint G I = ontoPaint H I := by
  classical
  exact (Nat.card_congr (paintEquiv G (I := I))).trans
    ((orderedRecovery hn h _).trans (Nat.card_congr (paintEquiv H)).symm)

end GraphReconstructionDeckAndAlgebraicSystems
