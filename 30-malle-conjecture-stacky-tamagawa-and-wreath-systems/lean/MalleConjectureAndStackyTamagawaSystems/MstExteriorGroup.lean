import Mathlib.Algebra.Group.MinimalAxioms
import MalleConjectureAndStackyTamagawaSystems.MstExteriorForm
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Abel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

def ExteriorGroup := BitVector × CenterVector

def vectorPart (x : ExteriorGroup) : BitVector := Prod.fst x
def centerPart (x : ExteriorGroup) : CenterVector := Prod.snd x
def packVector (x : BitVector) (c : CenterVector) : ExteriorGroup := (x,c)

instance exteriorMul : Mul ExteriorGroup :=
  ⟨fun x y => packVector (vectorPart x + vectorPart y)
    (centerPart x + centerPart y + carryForm (vectorPart x) (vectorPart y))⟩

instance exteriorOne : One ExteriorGroup := ⟨packVector 0 0⟩
instance exteriorInv : Inv ExteriorGroup :=
  ⟨fun x => packVector (-vectorPart x) (-centerPart x - carryForm (-vectorPart x) (vectorPart x))⟩

theorem packMul (x y : BitVector) (c d : CenterVector) :
    packVector x c * packVector y d = packVector (x+y) (c+d+carryForm x y) := rfl

instance exteriorGroupLaw : Group ExteriorGroup := Group.ofLeftAxioms
  (by
    intro a b c
    change packVector ((vectorPart a + vectorPart b) + vectorPart c)
      (centerPart a + centerPart b + carryForm (vectorPart a) (vectorPart b) +
        centerPart c + carryForm (vectorPart a + vectorPart b) (vectorPart c)) =
      packVector (vectorPart a + (vectorPart b + vectorPart c))
      (centerPart a + (centerPart b + centerPart c + carryForm (vectorPart b) (vectorPart c)) +
        carryForm (vectorPart a) (vectorPart b + vectorPart c))
    rw [carryLeft,carryRight]
    congr 1 <;> abel)
  (by
    intro x
    change packVector (0 + vectorPart x) (0 + centerPart x + carryForm 0 (vectorPart x)) = _
    rw [carryZero,zero_add,zero_add,add_zero]
    rfl)
  (by
    intro x
    change packVector (-vectorPart x + vectorPart x)
      (-centerPart x - carryForm (-vectorPart x) (vectorPart x) +
        centerPart x + carryForm (-vectorPart x) (vectorPart x)) = packVector 0 0
    congr 1 <;> abel)

theorem vectorMul (x y : ExteriorGroup) :
    vectorPart (x*y) = vectorPart x + vectorPart y := rfl

theorem exteriorOrder : Nat.card ExteriorGroup = 512 := by
  unfold ExteriorGroup BitVector CenterVector
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card]

end MalleConjectureAndStackyTamagawaSystems
