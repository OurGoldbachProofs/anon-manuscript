import GraphReconstructionDeckAndAlgebraicSystems.GrdTwistBase
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

abbrev TwistColor := Fin 14 → Bool

-- In the interior case add the color difference of the two terminals to
-- the second copy. The other two maps are inverse changes of coordinates
-- for the endpoint-deleted cards.
def twistZero (f : TwistColor) : TwistColor :=
  ![f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8 ^^ (f 11 ^^ f 12), f 10,
    f 9 ^^ (f 11 ^^ f 12), f 13, f 11, f 12]

def twistOne (f : TwistColor) : TwistColor :=
  ![f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8 ^^ (f 12 ^^ f 13),
    f 10 ^^ (f 12 ^^ f 13), f 9, f 12, f 13, f 11]

def twistShift (f : TwistColor) (v : Fin 14) : Bool :=
  if v.val < 8 then f v else f v ^^ (f 0 ^^ f 1)

theorem twistZeroOne (f : TwistColor) : twistZero (twistOne f) = f := by
  funext i
  fin_cases i <;> simp [twistZero, twistOne]

theorem twistOneZero (f : TwistColor) : twistOne (twistZero f) = f := by
  funext i
  fin_cases i <;> simp [twistZero, twistOne]

theorem twistShiftShift (f : TwistColor) : twistShift (twistShift f) = f := by
  funext i
  by_cases hi : i.val < 8 <;> simp [twistShift, hi]

def twistColors (t : Fin 15) : Equiv.Perm TwistColor :=
  if t = 0 then ⟨twistZero, twistOne, twistOneZero, twistZeroOne⟩
  else if t = 1 then ⟨twistOne, twistZero, twistZeroOne, twistOneZero⟩
  else ⟨twistShift, twistShift, twistShiftShift, twistShiftShift⟩

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

theorem twistBitLeft (a b c : Bool) : a = b ↔ (a ^^ (b ^^ c)) = c := by
  cases a <;> cases b <;> cases c <;> decide

theorem twistBitRight (a b c : Bool) : a = c ↔ (a ^^ (b ^^ c)) = b := by
  cases a <;> cases b <;> cases c <;> decide

theorem twistCheckZero (f : TwistColor) (e : Fin 18) (he : twistKeep false 0 e = true) :
    f (twistEnds false e).1 = f (twistEnds false e).2 ↔
      twistZero f (twistEnds true (twistIndex 0 e)).1 =
      twistZero f (twistEnds true (twistIndex 0 e)).2 := by
  fin_cases e <;> simp [twistKeep, twistEnds, twistEdges, List.getD, twistIndex, twistZero] at he ⊢
  · exact twistBitLeft _ _ _
  · exact twistBitRight _ _ _

theorem twistCheckOne (f : TwistColor) (e : Fin 18) (he : twistKeep false 1 e = true) :
    f (twistEnds false e).1 = f (twistEnds false e).2 ↔
      twistOne f (twistEnds true (twistIndex 1 e)).1 =
      twistOne f (twistEnds true (twistIndex 1 e)).2 := by
  fin_cases e <;> simp [twistKeep, twistEnds, twistEdges, List.getD, twistIndex, twistOne] at he ⊢
  · exact twistBitLeft _ _ _
  · exact twistBitRight _ _ _

theorem twistCheckShift (f : TwistColor) (e : Fin 18) :
    f (twistEnds false e).1 = f (twistEnds false e).2 ↔
      twistShift f (twistEnds true e).1 = twistShift f (twistEnds true e).2 := by
  fin_cases e <;> simp [twistEnds, twistEdges, List.getD, twistShift]
  all_goals
    first
    | exact eq_comm.trans ((twistBitLeft _ _ _).trans eq_comm)
    | exact eq_comm.trans ((twistBitRight _ _ _).trans eq_comm)

end GraphReconstructionDeckAndAlgebraicSystems
