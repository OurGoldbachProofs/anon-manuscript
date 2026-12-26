import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace TensorRigidity.NormalJet
open Polynomial Finset

variable {k K I : Type} [Field k] [Field K] [Algebra k K] [Fintype I]
  {d p e : ℕ}

theorem normal_product (u v w : K[X]) (hu : u.coeff 0 = 0) (hv : v.coeff 0 = 0) :
    (u * v * w).coeff 2 = u.coeff 1 * v.coeff 1 * w.coeff 0 := by
  obtain ⟨f,rfl⟩ := X_dvd_iff.mpr hu
  obtain ⟨g,rfl⟩ := X_dvd_iff.mpr hv
  rw [show X * f * (X * g) * w = X ^ 2 * (f * g * w) by ring,
    coeff_X_pow_mul _ 2 0, coeff_X_mul _ 0, coeff_X_mul _ 0]
  simp [coeff_mul]

/-- In separating coordinates the remaining coordinates are linear
combinations of the free ones with Frobenius-power coefficients. -/
theorem second_zero [ExpChar K p] (hd : 3 ≤ p ^ e) (a : I → K[X]) (u v : I → K) :
    (∑ i, a i ^ (p ^ e) * (C (u i) + X * C (v i))).coeff 2 = 0 := by
  rw [← lcoeff_apply, map_sum]
  refine sum_eq_zero fun i _ => ?_
  have he : X ∣ a i - C ((a i).coeff 0) := X_dvd_iff.mpr (by simp)
  obtain ⟨f,hf⟩ := he
  rw [lcoeff_apply, sub_eq_iff_eq_add.mp hf, add_pow_expChar_pow, mul_pow, add_mul,
    mul_assoc, coeff_add, coeff_X_pow_mul', ite_eq_right (by omega)]
  rw [← map_pow, coeff_C_mul, coeff_add, coeff_C, coeff_X_mul _ 1, coeff_C]
  simp

/-- A relation with d-th power coefficients is detected by dual
derivations, even though the function field need not be perfect. -/
theorem differential_test [DecidableEq I] (hchar : (d : K) = 0) (t x : I → K)
    (D : I → Derivation k K K) (hd : ∀ i j, D i (t j) = if i = j then 1 else 0)
    (h : ∑ i, t i * x i ^ d = 0) : x = 0 := by
  funext i
  have hs := congrArg (D i) h
  simp only [map_sum, Derivation.leibniz, Derivation.leibniz_pow, hd,
    nsmul_eq_mul, hchar, zero_mul, zero_add, smul_eq_mul, mul_ite, mul_one,
    mul_zero, map_zero] at hs
  simp only [sum_ite_eq, mem_univ, ↓reduceIte] at hs
  exact eq_zero_of_pow_eq_zero hs

/-- For the graph of the common support, P is one normal row, after
subtracting its constant value. B contracts all but two internal slots.
A vanishing second coefficient for every tail contraction kills the
entire first variation of this row. -/
theorem stationary [DecidableEq I] (hchar : (d : K) = 0) (t : I → K)
    (D : I → Derivation k K K) (hd : ∀ i j, D i (t j) = if i = j then 1 else 0)
    (P : I → K[X]) (hp : ∀ i, (P i).coeff 0 = 0)
    (B : (I → K) → I → I → K[X])
    (hform : ∀ x : I → K, ∑ i, ∑ j, x i * x j * (B x i j).coeff 0 =
      ∑ i, t i * x i ^ d)
    (hjet : ∀ x, (∑ i, ∑ j, P i * P j * B x i j).coeff 2 = 0) :
    ∀ i, (P i).coeff 1 = 0 := by
  let x := fun i => (P i).coeff 1
  suffices x = 0 from fun i => congrFun this i
  apply differential_test hchar t x D hd
  rw [← hform, ← hjet x]
  simp only [← lcoeff_apply, map_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    (normal_product _ _ _ (hp i) (hp j)).symm

end TensorRigidity.NormalJet
