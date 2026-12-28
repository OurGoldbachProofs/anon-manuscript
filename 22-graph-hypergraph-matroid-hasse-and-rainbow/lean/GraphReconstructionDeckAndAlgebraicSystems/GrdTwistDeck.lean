import GraphReconstructionDeckAndAlgebraicSystems.GrdTwistColors
import GraphReconstructionDeckAndAlgebraicSystems.GrdTwistTutte

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

theorem twistCheck (t : Fin 15) (f : TwistColor) (e : Fin 18)
    (he : e ∈ twistActive false t) :
    f (twistEnds false e).1 = f (twistEnds false e).2 ↔
      twistColors t f (twistEnds true (twistPerm t e)).1 =
      twistColors t f (twistEnds true (twistPerm t e)).2 := by
  by_cases h0 : t = 0
  · subst t
    exact twistCheckZero f e (Finset.mem_filter.mp he).2
  by_cases h1 : t = 1
  · subst t
    exact twistCheckOne f e (Finset.mem_filter.mp he).2
  have h : ¬t.val < 2 := by omega
  have hi : twistPerm t e = e := by
    change twistIndex t e = e
    simp [twistIndex, h]
  simp only [hi, twistColors, h0, h1, ↓reduceIte]
  exact twistCheckShift f e

theorem twistAllRanks (t : Fin 15) (a : Finset (Fin 18)) (ha : a ⊆ twistActive false t) :
    twistRank (twistEnds false) a =
      twistRank (twistEnds true) (a.map (twistPerm t).toEmbedding) := by
  apply twistRankOfColors _ _ _ _ (twistColors t)
  intro f
  constructor
  · intro h e he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp he
    exact (twistCheck t f i (ha hi)).mp (h i hi)
  · intro h i hi
    exact (twistCheck t f i (ha hi)).mpr (h _ (Finset.mem_map.mpr ⟨i, hi, rfl⟩))

theorem twistTutteCard (t : Fin 15) :
    twistTutte (twistEnds false) (twistActive false t) =
      twistTutte (twistEnds true) (twistActive true t) := by
  rw [← twistActiveMap]
  exact twistTutteTransport _ _ _ _ _ (twistCheck t)

noncomputable def twistTutteDeck (b : Bool) : Multiset (MvPolynomial (Fin 2) ℤ) :=
  (Finset.univ : Finset (Fin 14)).val.map fun v =>
    twistTutte (twistEnds b) (twistActive b v.castSucc)

theorem twistTutteDeckEq : twistTutteDeck false = twistTutteDeck true := by
  unfold twistTutteDeck
  exact congrArg (fun g => (Finset.univ : Finset (Fin 14)).val.map g)
    (funext fun v => twistTutteCard v.castSucc)

theorem twistWholeTutte : twistTutte (twistEnds false) Finset.univ =
    twistTutte (twistEnds true) Finset.univ := by
  have h : ∀ b, twistActive b 14 = Finset.univ := by decide +kernel
  simpa only [h] using twistTutteCard 14

end GraphReconstructionDeckAndAlgebraicSystems
