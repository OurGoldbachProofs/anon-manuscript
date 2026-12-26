import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExactOddAsymptotic.HigherDivisibility

open Matrix

section Carry

variable {R : Type*} [CommRing R] {n : ℕ}

/-- A lift followed by one shift gives the previous row times x minus H times
the next quotient. All n factors may be removed at once. -/
theorem carry_factor (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (x H : R)
    (h0 : ∀ j, A 0 j = B 0 j)
    (hs : ∀ (i : Fin n) j, A i.succ j = x * A i.castSucc j - H * B i.succ j) :
    A.det = (-H) ^ n * B.det := by
  let v : Fin (n + 1) → R := Fin.cons 1 (fun _ => -H)
  have hv : (∏ i, v i) = (-H) ^ n := by
    rw [Fin.prod_univ_succ]
    simp [v]
  rw [← hv, ← det_mul_column]
  apply det_eq_of_forall_row_eq_smul_add_pred (fun _ => x)
  · intro j
    simp [v, h0 j]
  · intro i j
    simp [v, hs i j]
    ring

theorem first_carry (a b a' b' x H u v : R)
    (ha : a' = x*a - H*u) (hb : b' = x*b - H*v) :
    a' * b - a * b' = H * (a*v-u*b) := by
  rw [ha, hb]
  ring

/-- For any number of slots the two surviving permutations give
an alternating minor multiplied by the other quotients. -/
theorem carry_minor (a b u v : R) (d : Fin n → R) :
    (a * v) * (∏ i, d i) - (b * u) * (∏ i, d i) =
      (∏ i, d i) * (a*v-u*b) := by ring

/-- An annihilating shift common to two polynomial representations
cancels the chosen generator. -/
theorem window_elimination (x y f g a b : R)
    (hx : f*x = a) (hy : g*x = b) (h : y = a*g-b*f) : y = 0 := by
  rw [h, ← hx, ← hy]
  ring

end Carry

section Symmetry

variable {K V : Type*} [Field K] [CommRing V] [Algebra K V]

/-- It suffices to test symmetry on any spanning set of multipliers. -/
theorem propagate_symmetry (M : V →ₗ[K] V →ₗ[K] K) (s : Set V)
    (span : Submodule.span K s = ⊤)
    (test : ∀ w ∈ s, ∀ y z, M (w*y) z = M (w*z) y)
    (w y z : V) : M (w*y) z = M (w*z) y := by
  have hw : w ∈ Submodule.span K s := by rw [span]; exact Submodule.mem_top
  induction hw using Submodule.span_induction with
  | mem w h => exact test w h y z
  | zero => simp
  | add u v _ _ hu hv =>
    simp only [add_mul, map_add, LinearMap.add_apply, hu, hv]
  | smul c u _ hu =>
    simp only [smul_mul_assoc, map_smul, LinearMap.smul_apply, hu]

theorem product_functional (M : V →ₗ[K] V →ₗ[K] K) (s : Set V)
    (span : Submodule.span K s = ⊤)
    (test : ∀ w ∈ s, ∀ y z, M (w*y) z = M (w*z) y)
    (x y : V) : M x y = M (x*y) 1 := by
  simpa using propagate_symmetry M s span test x 1 y

end Symmetry

end ExactOddAsymptotic.HigherDivisibility
