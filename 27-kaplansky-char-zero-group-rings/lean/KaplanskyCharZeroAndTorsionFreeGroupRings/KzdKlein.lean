import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Int.Defs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

set_option genCtorIdx false in
inductive Sheet
  | e | a | b | c

def codeSheet : Sheet → ℕ
  | .e => 0
  | .a => 1
  | .b => 2
  | .c => 3

instance decSheet : DecidableEq Sheet := by
  intro i j
  cases i <;> cases j <;> first | exact isTrue rfl | apply isFalse; intro h; have hh := congrArg codeSheet h; simp [codeSheet] at hh

def compose : Sheet → Sheet → Sheet
  | .e, j => j
  | .a, .e => .a
  | .a, .a => .e
  | .a, .b => .c
  | .a, .c => .b
  | .b, .e => .b
  | .b, .a => .c
  | .b, .b => .e
  | .b, .c => .a
  | .c, .e => .c
  | .c, .a => .b
  | .c, .b => .a
  | .c, .c => .e

instance sheetGroup : CommGroup Sheet where
  mul := compose
  one := .e
  inv i := i
  mul_assoc i j k := by cases i <;> cases j <;> cases k <;> rfl
  one_mul _ := rfl
  mul_one i := by cases i <;> rfl
  inv_mul_cancel i := by cases i <;> rfl
  mul_comm i j := by cases i <;> cases j <;> rfl

abbrev Lattice := ℤ × ℤ × ℤ

def turn : Sheet → Lattice → Lattice
  | .e, t => t
  | .a, (x,y,z) => (x,-y,-z)
  | .b, (x,y,z) => (-x,y,-z)
  | .c, (x,y,z) => (-x,-y,z)

def twist : Sheet → Sheet → Lattice
  | .a, .a | .a, .c => (1,0,0)
  | .b, .a => (-1,1,-1)
  | .b, .b => (0,1,0)
  | .b, .c => (-1,0,-1)
  | .c, .a => (0,-1,1)
  | .c, .b => (0,-1,0)
  | .c, .c => (0,0,1)
  | _, _ => (0,0,0)

theorem twistLaw (i j k : Sheet) :
    twist i j + twist (compose i j) k = turn i (twist j k) + twist i (compose j k) := by
  cases i <;> cases j <;> cases k <;> decide

theorem turnLaw (i j : Sheet) (t : Lattice) :
    turn (compose i j) t = turn i (turn j t) := by
  cases i <;> cases j <;> simp [compose, turn]

theorem turnSum (i : Sheet) (t u : Lattice) :
    turn i (t + u) = turn i t + turn i u := by
  cases i <;> simp [turn, add_comm]

end KaplanskyCharZeroAndTorsionFreeGroupRings
