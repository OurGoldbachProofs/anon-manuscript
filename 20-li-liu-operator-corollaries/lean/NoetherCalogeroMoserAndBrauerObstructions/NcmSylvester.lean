import NoetherCalogeroMoserAndBrauerObstructions.NcmLax
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

open Matrix Polynomial
variable {ι K : Type*} [DecidableEq ι] [Fintype ι] [Field K]

theorem intertwine_polynomial {A B H : Matrix ι ι K} (h : H * A = B * H) (p : K[X]) :
    H * aeval A p = aeval B p * H := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, mul_add, add_mul, hp, hq]
  | monomial n c =>
    have he : H * A ^ n = B ^ n * H := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, h, ← mul_assoc, pow_succ]
    rw [aeval_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def,
      mul_smul_comm, smul_mul_assoc, he]

theorem coprime_intertwiner_zero {A B H : Matrix ι ι K}
    (hc : IsCoprime A.charpoly B.charpoly) (h : H * A = B * H) : H = 0 := by
  obtain ⟨p, q, e⟩ := hc
  have r := congrArg (aeval B) e
  rw [map_add, map_mul, map_mul, aeval_self_charpoly, mul_zero, add_zero, map_one] at r
  have s := intertwine_polynomial h A.charpoly
  rw [aeval_self_charpoly, mul_zero] at s
  calc
    H = (aeval B p * aeval B A.charpoly) * H := by rw [r, one_mul]
    _ = 0 := by rw [mul_assoc, ← s, mul_zero]

def sylvester (A B : Matrix ι ι K) : Matrix ι ι K →ₗ[K] Matrix ι ι K where
  toFun H := H * A - B * H
  map_add' H L := by simp only [add_mul, mul_add]; abel
  map_smul' c H := by simp [smul_sub]

theorem sylvester_injective (A B : Matrix ι ι K) (h : IsCoprime A.charpoly B.charpoly) :
    Function.Injective (sylvester A B) := by
  apply (injective_iff_map_eq_zero _).2
  intro H he
  exact coprime_intertwiner_zero h (sub_eq_zero.mp he)

theorem sylvester_solution (A B C : Matrix ι ι K) (h : IsCoprime A.charpoly B.charpoly) :
    ∃! U, U * A - B * U = C := by
  have hi := sylvester_injective A B h
  obtain ⟨U, hu⟩ := (LinearMap.injective_iff_surjective.mp hi) C
  exact ⟨U, hu, fun _ hv => hi (hv.trans hu.symm)⟩

end NoetherCalogeroMoserAndBrauerObstructions
