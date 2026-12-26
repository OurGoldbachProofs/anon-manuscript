import AllGenusPrimeTwist.QuadraticPencil

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace AllGenusPrimeTwist.Pencil
open Matrix
variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι]

/-- A fixed quadratic equation in coordinates relative to the first graph. -/
def equation (J : Matrix ι ι K) (f : (ι → K) →ₗ[K] K) (x y : ι → K) :=
  dotProduct x (J *ᵥ y) + (f y)^2

theorem contains [CharP K 2] (J N : Matrix ι ι K)
    (alt : ∀ x, dotProduct x (J *ᵥ x) = 0)
    (sq : N * N = 0) (f : (ι → K) →ₗ[K] K)
    (diag : ∀ x, dotProduct x (J *ᵥ (N *ᵥ x)) = (f x)^2)
    (x : ι → K) (z : K) : equation J f x (change N z *ᵥ x) = 0 := by
  have hf : f (N *ᵥ x) = 0 := by
    have h := diag (N *ᵥ x)
    rw [mulVec_mulVec x N N,sq,zero_mulVec,mulVec_zero,dotProduct_zero] at h
    exact sq_eq_zero_iff.mp h.symm
  rw [equation, change, add_mulVec, smul_mulVec, one_mulVec, smul_mulVec,
    map_add, map_smul, map_smul, hf, smul_zero, add_zero, mulVec_add,
    mulVec_smul, mulVec_smul, dotProduct_add, dotProduct_smul, dotProduct_smul,
    alt, diag, smul_zero, zero_add, smul_eq_mul, smul_eq_mul, mul_pow]
  exact CharTwo.add_self_eq_zero _

end AllGenusPrimeTwist.Pencil
