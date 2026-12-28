import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Group

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

-- Subwords of XXY and XYY. Multiplication is deconcatenation of words.
@[ext] structure Jet where
  x : ZMod 2
  y : ZMod 2
  xx : ZMod 2
  xy : ZMod 2
  yy : ZMod 2
  xxy : ZMod 2
  xyy : ZMod 2

def jetMul (a b : Jet) : Jet :=
  ⟨a.x + b.x, a.y + b.y, a.xx + b.xx + a.x * b.x,
   a.xy + b.xy + a.x * b.y, a.yy + b.yy + a.y * b.y,
   a.xxy + b.xxy + a.xx * b.y + a.x * b.xy,
   a.xyy + b.xyy + a.xy * b.y + a.x * b.yy⟩

def jetInv (a : Jet) : Jet :=
  ⟨-a.x, -a.y, -a.xx + a.x * a.x, -a.xy + a.x * a.y, -a.yy + a.y * a.y,
   -a.xxy - (-a.xx + a.x * a.x) * a.y + a.x * a.xy,
   -a.xyy - (-a.xy + a.x * a.y) * a.y + a.x * a.yy⟩

instance jetGroup : Group Jet where
  mul := jetMul
  one := ⟨0,0,0,0,0,0,0⟩
  inv := jetInv
  mul_assoc a b c := by
    change jetMul (jetMul a b) c = jetMul a (jetMul b c)
    ext <;> simp only [jetMul] <;> ring
  mul_one a := by
    change jetMul a ⟨0,0,0,0,0,0,0⟩ = a
    ext <;> simp [jetMul]
  one_mul a := by
    change jetMul ⟨0,0,0,0,0,0,0⟩ a = a
    ext <;> simp [jetMul]
  inv_mul_cancel a := by
    change jetMul (jetInv a) a = ⟨0,0,0,0,0,0,0⟩
    ext <;> simp only [jetMul, jetInv] <;> ring

def jetX : Jet := ⟨1,0,0,0,0,0,0⟩

def jetY : Jet := ⟨0,1,0,0,0,0,0⟩

end BostonMarkinMinimalRamificationLifting

end
