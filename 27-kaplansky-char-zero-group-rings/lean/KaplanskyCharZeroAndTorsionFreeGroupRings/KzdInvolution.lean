import KaplanskyCharZeroAndTorsionFreeGroupRings.KzdTrace
import Mathlib.Tactic.Abel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

variable {G K : Type*} [Group G] [CommRing K] [Nontrivial K] [StarRing K]

theorem involutionPair (s : G) (h : s*s=1) (ne : s ≠ 1) :
    ∃ u v : MonoidAlgebra K G, u ≠ 0 ∧ v ≠ 0 ∧ adjG u = u ∧ adjG v = v ∧
      adjG u * u = u * adjG u ∧ u*v = 0 := by
  let t : MonoidAlgebra K G := MonoidAlgebra.single s 1
  have sq : t*t=1 := by simp [t, MonoidAlgebra.single_mul_single,h,MonoidAlgebra.one_def]
  have sym : adjG t=t := by
    have hi : s⁻¹ = s := inv_eq_of_mul_eq_one_left h
    simp [t,adjSingle,hi]
  have z : t.coeff 1 = 0 := by simp [t,ne]
  refine ⟨1+t,1-t,?_,?_,by rw [adjAdd,adjOne,sym],by rw [adjSub,adjOne,sym],
    by rw [adjAdd,adjOne,sym],?_⟩
  · intro e
    have he := congrArg traceG e
    rw [traceAdd, traceOne, show traceG t = 0 from z, add_zero] at he
    exact one_ne_zero he
  · intro e
    have he := congrArg traceG e
    rw [traceSub, traceOne, show traceG t = 0 from z, sub_zero] at he
    exact one_ne_zero he
  · rw [add_mul, one_mul, mul_sub, sq, mul_one]; abel

end KaplanskyCharZeroAndTorsionFreeGroupRings
