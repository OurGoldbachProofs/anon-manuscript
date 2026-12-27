import KaplanskyCharZeroAndTorsionFreeGroupRings.KzdIdempotent
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Rat.Cast.CharZero

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

variable {G : Type*} [Group G]

theorem directlyFinite {K : Type*} [RCLike K] {a b : MonoidAlgebra K G} (h : a*b=1) :
    b*a=1 := by
  have e : (1-b*a)*(1-b*a) = 1-b*a := by
    rw [sub_mul, one_mul, mul_sub, mul_one, mul_assoc b a (b*a), ← mul_assoc a b a, h,
      one_mul, sub_self, sub_zero]
  by_contra hn
  have p := (idempotentPositive e (sub_ne_zero.mpr (Ne.symm hn))).1
  rw [traceSub, traceCycle, h, sub_self, map_zero] at p
  exact lt_irrefl _ p

theorem rationalDirect {a b : MonoidAlgebra ℚ G} (h : a*b=1) : b*a=1 := by
  let f := MonoidAlgebra.mapRingHom G (algebraMap ℚ ℝ)
  have aux := directlyFinite (show f a * f b = 1 by rw [← map_mul, h, map_one])
  rw [← map_mul, ← map_one f] at aux
  ext g
  exact (algebraMap ℚ ℝ).injective (congrArg (fun u => u.coeff g) aux)

theorem complexDirect {a b : MonoidAlgebra ℂ G} (h : a*b=1) : b*a=1 := directlyFinite h

end KaplanskyCharZeroAndTorsionFreeGroupRings
