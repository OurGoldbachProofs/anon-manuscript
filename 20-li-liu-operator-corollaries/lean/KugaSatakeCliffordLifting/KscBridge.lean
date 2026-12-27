import KugaSatakeCliffordLifting.KscSimilarity
import KugaSatakeCliffordLifting.KscInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace KugaSatakeCliffordLifting

open CliffordAlgebra
variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  {Q : QuadraticForm ℚ V} {R : QuadraticForm ℚ W} {d : ℚ}

theorem transport (f : V ≃ₗ[ℚ] W) (hd : d ≠ 0) (h : ∀ v, R (f v) = d * Q v) (t v : V) :
    (similarity f hd h).toLinearEquiv.conj (psi Q t v) = d⁻¹ • psi R (f t) (f v) := by
  apply LinearMap.ext
  intro x
  change similarity f hd h (psi Q t v ((similarity f hd h).symm x)) = d⁻¹ • psi R (f t) (f v) x
  rw [intertwine, AlgEquiv.apply_symm_apply]

theorem tracePair [FiniteDimensional ℚ (even R)] (a u w : W) :
    2 * LinearMap.trace ℚ (even R) (psi R a u * psi R a w) =
      (R a * (Module.finrank ℚ (even R) : ℚ)) * R.polarBilin u w := by
  have he := congrArg (LinearMap.trace ℚ (even R)) (psiClifford (Q := R) a u w)
  rw [map_add, LinearMap.trace_mul_comm ℚ (psi R a w), map_smul, LinearMap.trace_one,
    smul_eq_mul] at he
  rw [two_mul, he, QuadraticMap.polarBilin_apply_apply]
  ring

theorem similarityCycle [FiniteDimensional ℚ (even R)] (f : V ≃ₗ[ℚ] W)
    (hd : d ≠ 0) (h : ∀ v, R (f v) = d * Q v) (t : V) (ht : Q t ≠ 0)
    (sep : Function.Injective R.polarBilin)
    (A : CycleMaps V W (Module.End ℚ (even Q)) (Module.End ℚ (even R)))
    (left : psi Q t ∈ A.left) (right : psi R (f t) ∈ A.right)
    (ab : (similarity f hd h).toLinearEquiv.conj.toLinearMap ∈ A.middle)
    (adj : ∀ x w, R.polarBilin (A.transpose (psi R (f t)) x) w =
      2 * LinearMap.trace ℚ (even R) (x * psi R (f t) w)) :
    f.toLinearMap ∈ A.composite := by
  let k := R (f t) * (Module.finrank ℚ (even R) : ℚ)
  have hk : k ≠ 0 := by
    have hp : 0 < Module.finrank ℚ (even R) := Module.finrank_pos
    unfold k
    rw [h]
    exact mul_ne_zero (mul_ne_zero hd ht) (by positivity)
  have retract (v : W) : A.transpose (psi R (f t)) (psi R (f t) v) = k • v := by
    apply sep
    apply LinearMap.ext
    intro w
    rw [adj, tracePair, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have e := A.compose _ left _ ab _ (A.duality _ right)
  have eq : (A.transpose (psi R (f t))).comp
      ((similarity f hd h).toLinearEquiv.conj.toLinearMap.comp (psi Q t)) =
      (d⁻¹*k) • f.toLinearMap := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, transport, map_smul, retract,
      smul_smul, LinearMap.smul_apply]
  rw [eq] at e
  simpa only [inv_smul_smul₀ (mul_ne_zero (inv_ne_zero hd) hk)] using
    A.composite.smul_mem (d⁻¹*k)⁻¹ e

end KugaSatakeCliffordLifting
