import KaplanskyCharZeroAndTorsionFreeGroupRings.KzdTrace
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

variable {G K : Type*} [Group G] [RCLike K]

noncomputable def energy (u : MonoidAlgebra K G) : ℝ :=
  RCLike.re (traceG (adjG u * u))

theorem traceEnergy (u : MonoidAlgebra K G) :
    traceG (adjG u * u) = ((∑ g ∈ u.coeff.support, ‖u.coeff g‖ ^ 2 : ℝ) : K) := by
  rw [traceSquares, RCLike.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]

theorem energyEq (u : MonoidAlgebra K G) :
    energy u = ∑ g ∈ u.coeff.support, ‖u.coeff g‖ ^ 2 := by
  rw [energy, traceEnergy, RCLike.ofReal_re]

theorem traceReal (u : MonoidAlgebra K G) : traceG (adjG u * u) = (energy u : K) := by
  rw [energyEq, traceEnergy]

theorem energyNonneg (u : MonoidAlgebra K G) : 0 ≤ energy u := by
  rw [energyEq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem energyPos {u : MonoidAlgebra K G} (h : u ≠ 0) : 0 < energy u := by
  have ns := Finsupp.support_nonempty_iff.mpr (mt MonoidAlgebra.coeff_eq_zero.mp h)
  rw [energyEq]
  exact Finset.sum_pos (fun _ hg => sq_pos_of_pos (norm_pos_iff.mpr (Finsupp.mem_support_iff.mp hg))) ns

theorem energyCoeff (u : MonoidAlgebra K G) (i : G) : ‖u.coeff i‖ ^ 2 ≤ energy u := by
  by_cases hi : u.coeff i = 0
  · simpa [hi] using energyNonneg u
  rw [energyEq]
  exact Finset.single_le_sum (f := fun g => ‖u.coeff g‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finsupp.mem_support_iff.mpr hi)

theorem energyAdj (u : MonoidAlgebra K G) : energy (adjG u) = energy u := by
  rw [energy, adjTwice, traceCycle, energy]

theorem energyOne : energy (1 : MonoidAlgebra K G) = 1 := by
  rw [energy, adjOne, one_mul, traceOne, RCLike.one_re]

theorem energyZero : energy (0 : MonoidAlgebra K G) = 0 := by
  rw [energyEq]; simp

theorem energyAdd (u v : MonoidAlgebra K G) : energy (u+v) ≤ 2 * (energy u + energy v) := by
  have h := energyNonneg (u-v)
  simp only [energy, adjSub, adjAdd, sub_mul, mul_sub, add_mul, mul_add, traceSub, traceAdd,
    map_add, map_sub] at h ⊢
  linarith

theorem energySub (u v : MonoidAlgebra K G) :
    energy (u-v) = energy u + energy v - 2 * RCLike.re (traceG (adjG u * v)) := by
  have e := traceAdj (adjG u * v)
  rw [adjMul, adjTwice] at e
  simp only [energy, adjSub, sub_mul, mul_sub, traceSub, map_sub, e, RCLike.star_def,
    RCLike.conj_re]
  ring

end KaplanskyCharZeroAndTorsionFreeGroupRings
