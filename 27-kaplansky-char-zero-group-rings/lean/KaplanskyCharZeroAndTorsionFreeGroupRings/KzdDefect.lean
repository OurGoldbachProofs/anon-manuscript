import KaplanskyCharZeroAndTorsionFreeGroupRings.KzdBounds
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

variable {G K : Type*} [Group G] [RCLike K]

noncomputable def mirror (e : MonoidAlgebra K G) := e + adjG e - 1

theorem adjMirror (e : MonoidAlgebra K G) : adjG (mirror e) = mirror e := by
  rw [mirror, adjSub, adjAdd, adjTwice, adjOne, add_comm]

theorem mirrorExpands (e r : MonoidAlgebra K G) (h : e*e=e) :
    energy r ≤ energy (mirror e * r) := by
  have h' := congrArg adjG h
  rw [adjMul] at h'
  have aux : mirror e * mirror e = 1 + adjG (e-adjG e) * (e-adjG e) := by
    rw [mirror, adjSub, adjTwice]
    simp only [sub_mul, mul_sub, add_mul, mul_add, mul_one, one_mul, h, h']
    abel
  have p := energyNonneg ((e-adjG e)*r)
  rw [energy, adjMul, mul_assoc] at p
  conv_rhs => rw [energy, adjMul, adjMirror, mul_assoc, ← mul_assoc (mirror e), aux,
    add_mul, one_mul, mul_add, traceAdd, map_add, mul_assoc (adjG (e-adjG e))]
  exact le_add_of_nonneg_right p

end KaplanskyCharZeroAndTorsionFreeGroupRings
