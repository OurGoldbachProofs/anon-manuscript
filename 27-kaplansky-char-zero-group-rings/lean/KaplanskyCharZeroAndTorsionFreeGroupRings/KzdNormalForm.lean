import KaplanskyCharZeroAndTorsionFreeGroupRings.KzdRelations

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

variable {H : Type*} [Group H] (a b : H)

def coreValue (v : Lattice) := (a^2)^v.1 * (b^2)^v.2.1 * ((a*b)^2)^v.2.2

def repValue : Sheet → H
  | .e => 1
  | .a => a
  | .b => b
  | .c => a*b

def wordValue (g : P) : H := coreValue a b g.v * repValue a b g.s

theorem coreAdd (u : b*a^2=(a^2)⁻¹*b) (v : a*b^2=(b^2)⁻¹*a) (r t : Lattice) :
    coreValue a b (r+t) = coreValue a b r * coreValue a b t := by
  obtain ⟨xy,xz,yz⟩ := translationRelations a b u v
  have hx := xy.symm.zpow_zpow r.2.1 t.1
  have hz := (xz.symm.zpow_zpow r.2.2 t.1).mul_right (yz.symm.zpow_zpow r.2.2 t.2.1)
  simp only [coreValue, Prod.fst_add, Prod.snd_add, zpow_add]
  rw [hz.mul_mul_mul_comm, hx.mul_mul_mul_comm]

theorem stepA (u : b*a^2=(a^2)⁻¹*b) (v : a*b^2=(b^2)⁻¹*a) (s : Sheet) :
    coreValue a b (twist s .a) * repValue a b (compose s .a) = repValue a b s * a := by
  cases s
  · simp [twistLeft, coreValue, repValue, compose]
  · simp [show twist .a .a = (1,0,0) from rfl, coreValue, repValue, compose, pow_two]
  · simpa [show twist .b .a = (-1,1,-1) from rfl, coreValue, repValue, compose] using
      (rewriteBA a b u).symm
  · simpa [show twist .c .a = (0,-1,1) from rfl, coreValue, repValue, compose] using
      (rewriteCA a b v).symm

theorem stepB (v : a*b^2=(b^2)⁻¹*a) (s : Sheet) :
    coreValue a b (twist s .b) * repValue a b (compose s .b) = repValue a b s * b := by
  cases s
  · simp [twistLeft, coreValue, repValue, compose]
  · simp [show twist .a .b = (0,0,0) from rfl, coreValue, repValue, compose]
  · simp [show twist .b .b = (0,1,0) from rfl, coreValue, repValue, compose, pow_two]
  · simpa [show twist .c .b = (0,-1,0) from rfl, coreValue, repValue, compose,
      mul_assoc, pow_two] using v.symm

theorem wordStep (u : b*a^2=(a^2)⁻¹*b) (v : a*b^2=(b^2)⁻¹*a) (g : P) (s : Sheet) :
    wordValue a b (g*repP s) =
      coreValue a b g.v * (coreValue a b (twist g.s s) * repValue a b (compose g.s s)) := by
  have z : turn g.s (0,0,0) = 0 := by cases g.s <;> rfl
  change coreValue a b (g.v + turn g.s (0,0,0) + twist g.s s) * _ = _
  rw [z, add_zero, coreAdd a b u v, mul_assoc]
  rfl

end KaplanskyCharZeroAndTorsionFreeGroupRings
