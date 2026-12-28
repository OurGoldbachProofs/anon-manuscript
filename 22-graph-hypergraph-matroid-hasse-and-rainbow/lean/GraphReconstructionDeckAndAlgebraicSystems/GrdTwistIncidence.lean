import GraphReconstructionDeckAndAlgebraicSystems.GrdTwistIsolate
import GraphReconstructionDeckAndAlgebraicSystems.GrdSwitchGraph

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

-- The indexed Tutte expansion and the spectral matrices use exactly the
-- same simple graphs. Pair membership accounts for either orientation.
theorem twistJointIncidence :
    ∀ (b : Bool) (x y : Joint), jointEdge b x y ↔
      ∃ e : Fin 18, twistEnds b e = (x,y) ∨ twistEnds b e = (y,x) := by
  decide +kernel

theorem twistJointCardIncidence (b : Bool) (v : Joint) (x y : Fin 13) :
    (jointGraph b).Adj (v.succAbove x) (v.succAbove y) ↔
      ∃ e ∈ twistActive b v.castSucc,
        twistDeletedEnds b v e = (x,y) ∨ twistDeletedEnds b v e = (y,x) := by
  change (jointEdge b _ _ = true) ↔ _
  rw [twistJointIncidence]
  have aux (e : Fin 18) (i j : Fin 13)
      (h : twistEnds b e = (v.succAbove i, v.succAbove j)) :
      e ∈ twistActive b v.castSucc ∧ twistDeletedEnds b v e = (i,j) := by
    have ha : e ∈ twistActive b v.castSucc := by
      simp only [twistActive, Finset.mem_filter, Finset.mem_univ, true_and,
        twistKeep, Bool.and_eq_true, bne_iff_ne, h, Fin.val_castSucc]
      exact ⟨fun he => v.succAbove_ne i (Fin.ext he.symm),
        fun he => v.succAbove_ne j (Fin.ext he.symm)⟩
    have hr := (twistLiftEdge b v e ha).symm.trans h
    exact ⟨ha, Prod.ext (Fin.succAbove_right_injective (congrArg Prod.fst hr))
      (Fin.succAbove_right_injective (congrArg Prod.snd hr))⟩
  constructor
  · rintro ⟨e,h | h⟩
    · exact ⟨e,(aux e x y h).1,Or.inl (aux e x y h).2⟩
    · exact ⟨e,(aux e y x h).1,Or.inr (aux e y x h).2⟩
  · rintro ⟨e,he,h | h⟩
    · refine ⟨e,Or.inl ?_⟩
      rw [twistLiftEdge b v e he,h]
    · refine ⟨e,Or.inr ?_⟩
      rw [twistLiftEdge b v e he,h]

theorem twistJointCardUnique (b : Bool) (v : Joint) (i j : Fin 18)
    (hi : i ∈ twistActive b v.castSucc) (hj : j ∈ twistActive b v.castSucc)
    (he : twistDeletedEnds b v i = twistDeletedEnds b v j) : i = j := by
  apply (twistSimpleIndices b i).2
  rw [twistLiftEdge b v i hi, twistLiftEdge b v j hj, he]

end GraphReconstructionDeckAndAlgebraicSystems
