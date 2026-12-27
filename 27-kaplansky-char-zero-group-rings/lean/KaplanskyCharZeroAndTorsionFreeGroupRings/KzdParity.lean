import Mathlib.Data.List.Sort
import KaplanskyCharZeroAndTorsionFreeGroupRings.KzdLattice
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

abbrev BinaryRing := MonoidAlgebra (ZMod 2) P

noncomputable def basisP (g : P) : BinaryRing := MonoidAlgebra.single g 1

noncomputable def binarySum (l : List P) : BinaryRing := (l.map basisP).sum

def gridP (l m : List P) := l.flatMap fun i => m.map (i * ·)

theorem basisProduct (a b : P) : basisP a * basisP b = basisP (a*b) := by
  simp [basisP, MonoidAlgebra.single_mul_single]

theorem binaryAppend (l m : List P) : binarySum (l ++ m) = binarySum l + binarySum m := by
  simp [binarySum]

theorem gridSum (l m : List P) :
    binarySum (gridP l m) = binarySum l * binarySum m := by
  induction l with
  | nil => simp [binarySum, gridP]
  | cons x l ih =>
    change binarySum (m.map (x * ·) ++ gridP l m) = (basisP x + binarySum l) * binarySum m
    rw [binaryAppend, ih, add_mul]
    simp [binarySum, Function.comp_def, ← basisProduct, List.sum_map_mul_left]

theorem basisPair (a : P) : basisP a + basisP a = 0 := by
  rw [basisP, ← MonoidAlgebra.single_add, show (1:ZMod 2)+1=0 by decide,
    MonoidAlgebra.single_zero]

def paired (l : List P) : Bool :=
  List.rec (motive := fun _ : List P => Option P → Bool)
    Option.isNone (fun x _ k w => Option.rec (k (some x))
      (fun y => decide (y=x) && k none) w) l none

theorem pairedZero (l : List P) (h : paired l = true) : binarySum l = 0 := by
  cases l with
  | nil => rfl
  | cons a m =>
    cases m with
    | nil => contradiction
    | cons b l =>
      change (decide (a=b) && paired l) = true at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [h.1]
      change basisP b + (basisP b + binarySum l) = 0
      rw [pairedZero l h.2, add_zero, basisPair]

def priorityP (g : P) : ℤ :=
  100000 * (match g.s with | .e => 0 | .a => 1 | .b => 2 | .c => 3) +
    625 * g.v.1 + 25 * g.v.2.1 + g.v.2.2

def binaryTest (l m : List P) : Bool :=
  paired ((1 :: gridP l m).insertionSort (fun a b => priorityP a ≤ priorityP b))

theorem binarySound (l m : List P) (h : binaryTest l m = true) :
    binarySum l * binarySum m = 1 := by
  have e := pairedZero _ h
  unfold binarySum at e
  rw [((List.perm_insertionSort _ _).map basisP).sum_eq] at e
  change basisP 1 + binarySum (gridP l m) = 0 at e
  rw [gridSum] at e
  exact add_left_cancel (e.trans (basisPair 1).symm)

end KaplanskyCharZeroAndTorsionFreeGroupRings
