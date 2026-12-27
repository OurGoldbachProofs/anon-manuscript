import KaplanskyCharZeroAndTorsionFreeGroupRings.KzdContraction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

variable {G K : Type*} [Group G] [RCLike K]

theorem momentPair (e r : MonoidAlgebra K G) (h : e*e=e) (s : adjG r = r)
    (c : Commute e r) :
    traceG (e * (mirror e * mirror e) * (r*r)) = (energy (e*r) : K) := by
  rw [(mirrorSquare e h).1, ← traceReal, adjMul, s, mul_assoc e (adjG e),
    mul_assoc e, traceCycle e]
  rw [mul_assoc _ (r*r) e, ← (c.mul_right c).eq, ← mul_assoc _ e, mul_assoc (adjG e) e e, h]
  rw [mul_assoc r, traceCycle r]
  simp only [mul_assoc]


theorem momentQuad (e r : MonoidAlgebra K G) (h : e*e=e) (s : adjG r = r)
    (c : Commute e r) :
    traceG (e * (mirror e * mirror e) * (mirror e * mirror e) * (r*r)) =
    (energy (mirror e * (e*r)) : K) := by
  have cm : Commute e (mirror e * mirror e) :=
    (mirrorSquare e h).1.trans (mirrorSquare e h).2.symm
  rw [(mirrorSquare e h).1, ← traceReal, adjMul, adjMul, s, adjMirror,
    mul_assoc e (adjG e), mul_assoc e, mul_assoc e, traceCycle e]
  rw [mul_assoc _ (r*r) e, ← (c.mul_right c).eq]
  simp only [mul_assoc]
  rw [traceCycle r]
  simp only [mul_assoc]
  rw [← mul_assoc (mirror e) (mirror e), ← mul_assoc (mirror e * mirror e) e, ← cm.eq]
  simp only [mul_assoc]

  rw [← mul_assoc e e, h]

end KaplanskyCharZeroAndTorsionFreeGroupRings
