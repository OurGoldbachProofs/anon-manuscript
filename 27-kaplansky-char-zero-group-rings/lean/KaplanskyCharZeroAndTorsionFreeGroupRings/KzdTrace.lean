import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Star.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

variable {R G : Type*} [CommRing R] [Group G]

def traceG (u : MonoidAlgebra R G) : R := u.coeff 1

theorem traceOne : traceG (1 : MonoidAlgebra R G) = 1 :=
  MonoidAlgebra.coeff_one_one

theorem traceAdd (u v : MonoidAlgebra R G) : traceG (u+v) = traceG u + traceG v := rfl

theorem traceSub (u v : MonoidAlgebra R G) : traceG (u-v) = traceG u - traceG v := rfl

theorem traceCycle (u v : MonoidAlgebra R G) : traceG (u*v) = traceG (v*u) := by
  simp only [traceG, MonoidAlgebra.coeff_mul_apply_left u v,
    MonoidAlgebra.coeff_mul_apply_right v u, mul_one, one_mul, mul_comm]

variable [StarRing R]

noncomputable def adjG (u : MonoidAlgebra R G) : MonoidAlgebra R G :=
  .ofCoeff ((u.coeff.equivMapDomain (Equiv.inv G)).mapRange star (star_zero R))

theorem adjCoeff (u : MonoidAlgebra R G) (g : G) : (adjG u).coeff g = star (u.coeff g⁻¹) := rfl

theorem adjTwice (u : MonoidAlgebra R G) : adjG (adjG u) = u := by
  ext g; simp [adjCoeff]

theorem adjAdd (u v : MonoidAlgebra R G) : adjG (u+v) = adjG u + adjG v := by
  ext g; simp [adjCoeff]

theorem adjSub (u v : MonoidAlgebra R G) : adjG (u-v) = adjG u - adjG v := by
  ext g; simp [adjCoeff]

theorem adjSingle (g : G) (r : R) :
    adjG (MonoidAlgebra.single g r) = MonoidAlgebra.single g⁻¹ (star r) := by
  classical
  ext k
  simp [adjCoeff, Finsupp.single_apply, inv_eq_iff_eq_inv, apply_ite star]

theorem adjZero : adjG (0 : MonoidAlgebra R G) = 0 := by ext; simp [adjCoeff]

theorem adjOne : adjG (1 : MonoidAlgebra R G) = 1 := by
  simp [MonoidAlgebra.one_def, adjSingle]

theorem adjMul (u v : MonoidAlgebra R G) : adjG (u*v) = adjG v * adjG u := by
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp [adjZero]
  | add a b ha hb => rw [add_mul, adjAdd, ha, hb, adjAdd, mul_add]
  | single a x =>
    induction v using MonoidAlgebra.induction_linear with
    | zero => simp [adjZero]
    | add c d hc hd => rw [mul_add, adjAdd, hc, hd, adjAdd, add_mul]
    | single b y => simp [MonoidAlgebra.single_mul_single, adjSingle, star_mul]

theorem traceAdj (u : MonoidAlgebra R G) : traceG (adjG u) = star (traceG u) := by
  simp [traceG, adjCoeff]

theorem traceSquares (u : MonoidAlgebra R G) :
    traceG (adjG u * u) = ∑ g ∈ u.coeff.support, star (u.coeff g) * u.coeff g := by
  simp [traceG, MonoidAlgebra.coeff_mul_apply_right, adjCoeff, Finsupp.sum]

end KaplanskyCharZeroAndTorsionFreeGroupRings
