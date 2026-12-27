import KaplanskyCharZeroAndTorsionFreeGroupRings.KzdScalars
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

variable {v u w : Level} {x y : BinaryRing}

theorem perturb (hi : initial v x) (hy : y ∈ band (epsP+v)) : initial v (x+y) :=
  approx hi (by rw [add_sub_cancel_left,add_comm v]; exact hy)

theorem shiftInitial (t : Lattice) (h : initial v x) : initial v (sh t*x) := by
  apply approx h
  have hs := weakRaise (by decide : epsP ≤ floorP) (diffShift t) (initMem h)
  rw [sub_mul, one_mul, add_comm epsP] at hs
  exact hs

theorem doubleShift (p t : Lattice) : raises (floorP+floorP) (sh (t+(p+p))-sh t) := by
  intro v x h
  have eq : sh (t+(p+p))-sh t = sh t*((sh p-1)*(sh p-1)) := by
    rw [shAdd, shAdd]
    have j : (sh p - 1)*(sh p - 1) = sh p * sh p - 1 := by
      rw [sub_mul, mul_sub, mul_one, one_mul]
      simp only [sub_eq_add_neg, binNeg]
      rw [add_assoc, ← add_assoc (sh p), binTwo, zero_add]
    rw [j,mul_sub,mul_one]
  rw [eq, mul_assoc]
  exact shStable t (raisesMul (diffShift p) (diffShift p) h)

theorem evenAction (g : P) (t : Lattice) :
    ∃ p : Lattice, g * vectorP t = vectorP (t+(p+p))*g := by
  have a (s : Sheet) : ∃ p : Lattice, turn s (vectorP t).v = (vectorP (t+(p+p))).v := by
    rcases t with ⟨x,y,z⟩
    cases s
    · exact ⟨0, by simp [turn]⟩
    · exact ⟨(-z,-y,-z), by simp [vectorP, transP, turn]; omega⟩
    · exact ⟨(-x,z,-z), by simp [vectorP, transP, turn]; omega⟩
    · exact ⟨(z-x,-y-z,0), by simp [vectorP, transP, turn]; omega⟩
  obtain ⟨p,hp⟩ := a g.s
  exact ⟨p,(turnAction g (vectorP t).v).trans (by rw [hp]; rfl)⟩

theorem commutatorError (g : P) (t : Lattice) (h : basisP g*x ∈ band v) :
    ((basisP g-1)*sh t-sh t*(basisP g-1))*x ∈ band (floorP+floorP+v) := by
  obtain ⟨p,hp⟩ := evenAction g t
  have e : basisP g * sh t = sh (t+(p+p))*basisP g := by
    rw [sh,sh,basisProduct,basisProduct,hp]
  have a : (basisP g-1)*sh t-sh t*(basisP g-1) =
      (sh (t+(p+p))-sh t)*basisP g := by
    rw [sub_mul, mul_sub, one_mul, mul_one, e, sub_mul]; abel
  rw [a, mul_assoc]
  exact doubleShift p t h

end KaplanskyCharZeroAndTorsionFreeGroupRings
