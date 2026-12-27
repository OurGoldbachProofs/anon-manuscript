import KaplanskyCharZeroAndTorsionFreeGroupRings.KzdKlein
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

structure P where
  v : Lattice
  s : Sheet
  deriving DecidableEq

def times (g h : P) : P :=
  ⟨g.v + turn g.s h.v + twist g.s h.s, compose g.s h.s⟩

def revP (g : P) : P := ⟨-(turn g.s g.v + twist g.s g.s), g.s⟩

theorem twistLeft (s : Sheet) : twist .e s = (0,0,0) := by cases s <;> rfl

theorem twistRight (s : Sheet) : twist s .e = (0,0,0) := by cases s <;> rfl

instance pGroup : Group P where
  one := ⟨(0,0,0), .e⟩
  mul := times
  inv := revP
  one_mul g := by
    change times ⟨(0,0,0), .e⟩ g = g
    rcases g with ⟨⟨x,y,z⟩,s⟩
    cases s <;> simp [times, turn, compose, twistLeft]
  mul_one g := by
    change times g ⟨(0,0,0), .e⟩ = g
    rcases g with ⟨⟨x,y,z⟩,s⟩
    cases s <;> simp [times, turn, compose, twistRight]
  mul_assoc g h k := by
    change times (times g h) k = times g (times h k)
    have e : compose (compose g.s h.s) k.s = compose g.s (compose h.s k.s) :=
      mul_assoc g.s h.s k.s
    simp only [times, turnSum, turnLaw, e, P.mk.injEq, and_true]
    rw [← add_assoc g.v (_ + _) (turn g.s (twist h.s k.s)), add_assoc _ (turn g.s (twist h.s k.s)) _, ← twistLaw]
    abel
  inv_mul_cancel g := by
    change times (revP g) g = ⟨(0,0,0), .e⟩
    have e : compose g.s g.s = .e := inv_mul_cancel g.s
    simp only [times, revP, e, add_assoc, neg_add_cancel]
    rfl

def pa : P := ⟨(0,0,0),.a⟩
def pb : P := ⟨(0,0,0),.b⟩
def pc : P := pa * pb

def transP (x y z : ℤ) : P := ⟨(x,y,z),.e⟩

theorem translateMul (x y z i j k : ℤ) :
    transP x y z * transP i j k = transP (x+i) (y+j) (z+k) := by
  change times _ _ = _
  simp [transP, times, turn, compose, twistLeft]

theorem paSq : pa ^ 2 = transP 1 0 0 := by decide
theorem pbSq : pb ^ 2 = transP 0 1 0 := by decide
theorem pcSq : pc ^ 2 = transP 0 0 1 := by decide
theorem relX : pb⁻¹ * pa ^ 2 * pb = (pa ^ 2)⁻¹ := by decide
theorem relY : pa⁻¹ * pb ^ 2 * pa = (pb ^ 2)⁻¹ := by decide

end KaplanskyCharZeroAndTorsionFreeGroupRings
