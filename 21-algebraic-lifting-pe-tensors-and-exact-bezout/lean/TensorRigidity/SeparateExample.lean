import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace TensorRigidity.Separate

variable (K : Type*) [Field K]

/-- The form (y,z) ↦ zᵀ Eᵢⱼ y. -/
def matrixUnit (i j : Fin 5) : (Fin 5 → K) →ₗ[K] (Fin 5 → K) →ₗ[K] K :=
  (LinearMap.proj j).smulRight (LinearMap.proj i)

/-- First three entries of the upper left two-by-two block, and the identity. -/
def quartet : Fin 4 → (Fin 5 → K) →ₗ[K] (Fin 5 → K) →ₗ[K] K :=
  ![matrixUnit K 0 0, matrixUnit K 0 1, matrixUnit K 1 0, ∑ i, matrixUnit K i i]

theorem matrixUnit_apply (i j : Fin 5) (y z : Fin 5 → K) :
    matrixUnit K i j y z = y j * z i := rfl

theorem identity_apply (y z : Fin 5 → K) :
    quartet K 3 y z = ∑ i, y i * z i := by
  change (∑ i, matrixUnit K i i) y z = _
  simp only [LinearMap.sum_apply, matrixUnit_apply]

theorem four_independent : LinearIndependent K (quartet K) := by
  apply (Fintype.linearIndependent_iff (R := K) (v := quartet K)).mpr
  intro g he i
  rw [Fin.sum_univ_four] at he
  have h (y z : Fin 5 → K) :
      g 0 * (y 0 * z 0) + g 1 * (y 1 * z 0) + g 2 * (y 0 * z 1) +
        g 3 * (∑ j, y j * z j) = 0 := by
    rw [← identity_apply]
    exact LinearMap.congr_fun (LinearMap.congr_fun he y) z
  have h3 : g 3 = 0 := by
    simpa [Pi.single_apply] using h (Pi.single 2 1) (Pi.single 2 1)
  fin_cases i
  · simpa [Pi.single_apply, h3] using h (Pi.single 0 1) (Pi.single 0 1)
  · simpa [Pi.single_apply, h3] using h (Pi.single 1 1) (Pi.single 0 1)
  · simpa [Pi.single_apply, h3] using h (Pi.single 0 1) (Pi.single 1 1)
  · exact h3

theorem four_full :
    Module.finrank K (Fin 5 → K) = 5 ∧
    (∀ y, (∀ i z, quartet K i y z = 0) → y = 0) ∧
    (∀ z, (∀ i y, quartet K i y z = 0) → z = 0) := by
  refine ⟨by simp, ?_, ?_⟩
  · intro y h
    ext j
    simpa [identity_apply, Pi.single_apply] using h 3 (Pi.single j 1)
  · intro z h
    ext j
    simpa [identity_apply, Pi.single_apply] using h 3 (Pi.single j 1)

theorem four_no_left (y : Fin 5 → K) :
    ¬ LinearIndependent K (fun i => quartet K i y) := by
  intro h
  have hy : y 0 ≠ 0 := by
    intro he
    apply h.ne_zero 0
    apply LinearMap.ext
    intro z
    change y 0 * z 0 = 0
    rw [he, zero_mul]
  let g : Fin 4 → K := ![y 1, -y 0, 0, 0]
  have he : (∑ i, g i • quartet K i y) = 0 := by
    rw [Fin.sum_univ_four]
    change y 1 • quartet K 0 y + (-y 0) • quartet K 1 y + (0 : K) • quartet K 2 y +
      (0 : K) • quartet K 3 y = 0
    rw [zero_smul, zero_smul, add_zero, add_zero]
    apply LinearMap.ext
    intro z
    change y 1 * (y 0 * z 0) + (-y 0) * (y 1 * z 0) = 0
    ring
  have hc : -y 0 = 0 :=
    (Fintype.linearIndependent_iff (R := K) (v := fun i => quartet K i y)).mp h g he 1
  exact hy (neg_eq_zero.mp hc)

theorem four_no_right (z : Fin 5 → K) :
    ¬ LinearIndependent K (fun i => (quartet K i).flip z) := by
  intro h
  have hz : z 0 ≠ 0 := by
    intro he
    apply h.ne_zero 0
    apply LinearMap.ext
    intro y
    change y 0 * z 0 = 0
    rw [he, mul_zero]
  let g : Fin 4 → K := ![z 1, 0, -z 0, 0]
  have he : (∑ i, g i • (quartet K i).flip z) = 0 := by
    rw [Fin.sum_univ_four]
    change z 1 • (quartet K 0).flip z + (0 : K) • (quartet K 1).flip z +
      (-z 0) • (quartet K 2).flip z + (0 : K) • (quartet K 3).flip z = 0
    rw [zero_smul, zero_smul, add_zero, add_zero]
    apply LinearMap.ext
    intro y
    change z 1 * (y 0 * z 0) + (-z 0) * (y 0 * z 1) = 0
    ring
  have hc : -z 0 = 0 :=
    (Fintype.linearIndependent_iff (R := K) (v := fun i => (quartet K i).flip z)).mp h g he 2
  exact hz (neg_eq_zero.mp hc)

end TensorRigidity.Separate
