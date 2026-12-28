import MalleConjectureAndStackyTamagawaSystems.MstTransporter

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {G : Type*} [Group G]

def orbitMapFiber (x : G) (y : (ConjClasses.mk x).carrier) :
    {f : G // conjugateLabel x f = y} ≃ transport x y.val where
  toFun f := ⟨f.val, congrArg Subtype.val f.property⟩
  invFun f := ⟨f.val, Subtype.ext f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem volumePartition [Fintype G] (x : G) [Fintype (ConjClasses.mk x).carrier] :
    ∑ y : (ConjClasses.mk x).carrier, Nat.card (transport x y.val) = Nat.card G := by
  classical
  have e := Fintype.card_congr (Equiv.sigmaFiberEquiv (conjugateLabel x))
  rw [Fintype.card_sigma] at e
  rw [Nat.card_eq_fintype_card, ← e]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Nat.card_congr (orbitMapFiber x y), Nat.card_eq_fintype_card]

end MalleConjectureAndStackyTamagawaSystems
