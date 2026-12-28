import MalleConjectureAndStackyTamagawaSystems.MstTamePairs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {G : Type*} [Group G]

def reverseTransport (x y : G) : transport x y ≃ transport y x where
  toFun f := ⟨f.val⁻¹, by obtain ⟨u,rfl⟩ := f; dsimp; group⟩
  invFun f := ⟨f.val⁻¹, by obtain ⟨u,rfl⟩ := f; dsimp; group⟩
  left_inv f := Subtype.ext (inv_inv _)
  right_inv f := Subtype.ext (inv_inv _)

theorem stableVolume [Fintype G] (q : ℕ) (c : ConjClasses G) (h : fixedClass q c) :
    Nat.card (tamePairs q c) = Nat.card G := by
  classical
  obtain ⟨x,rfl⟩ := ConjClasses.mk_surjective c
  rw [pairCount, ← volumePartition x]
  apply Finset.sum_congr rfl
  intro y _
  have e : IsConj y.val x := ConjClasses.mk_eq_mk_iff_isConj.mp
    (ConjClasses.mem_carrier_iff_mk_eq.mp y.property)
  rw [Nat.card_congr (reverseTransport x y.val)]
  exact transportConstant ((h _ y.property).symm.trans e)

theorem tameVolume [Fintype G] (q : ℕ) (c : ConjClasses G) [Decidable (fixedClass q c)] :
    Nat.card (tamePairs q c) = if fixedClass q c then Nat.card G else 0 := by
  split
  · exact stableVolume q c ‹_›
  · let _ := unstableEmpty q c ‹_›
    let _ : Fintype (tamePairs q c) := Fintype.ofIsEmpty
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]

end MalleConjectureAndStackyTamagawaSystems
