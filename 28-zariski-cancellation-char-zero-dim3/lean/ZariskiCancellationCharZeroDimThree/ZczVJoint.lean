import ZariskiCancellationCharZeroDimThree.ZczVInterpolation
import ZariskiCancellationCharZeroDimThree.ZczTDomain
import ZariskiCancellationCharZeroDimThree.ZczDRegular
import Mathlib.RingTheory.Localization.FractionRing

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree.Rees

variable {k : Type} [Field k] [CharZero k]

theorem generic_zero {F : Type} [Field F] [Algebra k F] (i : R k →ₐ[k] F)
    (hi : i (P k) ≠ 0) {a : R k} (h : ∀ u : kˣ, atUnit k u a = 0) : i a = 0 := by
  obtain ⟨n, p, hp, hP⟩ := interpolate_all i hi a
  have hq : p = 0 := by
    apply Danielewski.scalar_ext (k := k)
    intro u
    unfold Danielewski.scalar
    rw [hp, h, map_zero, mul_zero, Polynomial.eval_zero]
  rw [hq, Polynomial.eval_zero] at hP
  exact (mul_eq_zero.mp hP.symm).resolve_left (pow_ne_zero n hi)

/-- Nonzero fibers detect every element of the total ring. -/
theorem atUnit_joint_zero {a : R k} (h : ∀ u : kˣ, atUnit k u a = 0) : a = 0 := by
  let : IsDomain (R k) := domainR k
  let K := FractionRing (R k)
  let i := IsScalarTower.toAlgHom k (R k) K
  have hi : Function.Injective i := IsFractionRing.injective (R k) K
  have hp : i (P k) ≠ 0 := fun he => P_ne k (hi (he.trans (map_zero i).symm))
  exact hi ((generic_zero i hp h).trans (map_zero i).symm)

theorem atUnit_joint {a b : R k} (h : ∀ u : kˣ, atUnit k u a = atUnit k u b) :
    a = b := by
  apply sub_eq_zero.mp
  exact atUnit_joint_zero fun u => by rw [map_sub, h, sub_self]

end ZariskiCancellationCharZeroDimThree.Rees
