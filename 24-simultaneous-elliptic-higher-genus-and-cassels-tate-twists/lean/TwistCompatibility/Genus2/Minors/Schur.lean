import TwistCompatibility.Transfer.Binary
import Mathlib.LinearAlgebra.Matrix.Polynomial

noncomputable section
namespace TwistCompatibility.Genus2.Minors
open Matrix
variable {ι R L : Type} [CommRing R] [CommRing L] {r : ℕ}

/-- The one-dimensional identity or the two-dimensional exchange form. -/
def form (R : Type) [CommRing R] (r : ℕ) : Matrix (Fin r) (Fin r) R :=
  Matrix.of fun i j => if i.val + j.val + 1 = r then 1 else 0

theorem form_symm (R : Type) [CommRing R] (r : ℕ) : (form R r)ᵀ = form R r := by
  ext i j
  simp [form, add_comm j.val i.val]

def pull (P : Matrix (Fin r) ι R) := Pᵀ * form R r * P

theorem pull_symm (P : Matrix (Fin r) ι R) : (pull P)ᵀ = pull P := by
  rw [pull, transpose_mul, transpose_mul, form_symm, transpose_transpose, Matrix.mul_assoc]

theorem map_pull (f : R →+* L) (P : Matrix (Fin r) ι R) :
    (pull P).map f = pull (P.map f) := by
  have hh : (form R r).map f = form L r := by
    ext i j
    simp [form, apply_ite f]
  rw [pull, Matrix.map_mul, Matrix.map_mul, transpose_map, hh, pull]

variable [Fintype ι] [DecidableEq ι]

theorem map_det' (f : R →+* L) (A : Matrix ι ι R) : f A.det = (A.map f).det :=
  f.map_det _

omit [Fintype ι] [DecidableEq ι] in
theorem map_scaled (f : R →+* L) (t : R) (A : Matrix ι ι R) :
    (t • A).map f = f t • A.map f := by
  ext i j
  simp

variable [CharP R 2]

/-- The two cross terms cancel before any inversion of the background. -/
theorem small (hr : r = 1 ∨ r = 2) (T : Matrix (Fin r) (Fin r) R)
    (h : Tᵀ = T) (t : R) :
    (1 + t • (T * form R r)).det = 1 + t ^ r * T.det := by
  rcases hr with rfl | rfl
  · simp [Matrix.mul_apply, form]
  · have h10 : T 1 0 = T 0 1 := congrArg (fun B => B 0 1) h
    simp [det_fin_two, form, Matrix.mul_apply, Fin.sum_univ_two, h10]
    grind

theorem regular (hr : r = 1 ∨ r = 2) (A : Matrix ι ι R)
    (ha : Aᵀ = A) (hu : IsUnit A.det) (P : Matrix (Fin r) ι R) (t : R) :
    (A + t • pull P).det = A.det + t ^ r * (fromBlocks A Pᵀ P 0).det := by
  let := invertibleOfIsUnitDet A hu
  let T := P * A⁻¹ * Pᵀ
  have hs : Tᵀ = T := by
    unfold T
    rw [transpose_mul, transpose_mul, transpose_transpose, transpose_nonsing_inv, ha,
      Matrix.mul_assoc]
  rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv, zero_sub,
    show -T = T by ext i j; exact CharTwo.neg_eq _, pull,
    ← Matrix.smul_mul, det_add_mul _ _ hu, Matrix.mul_smul, ← Matrix.mul_assoc,
    small hr T hs]
  ring

open Polynomial in
/-- Shift by a formal scalar on the diagonal, then specialize the identity at zero.
This covers singular and zero-dimensional background matrices as well. -/
theorem oneBlock [IsDomain R] (hr : r = 1 ∨ r = 2) (A : Matrix ι ι R)
    (ha : Aᵀ = A) (P : Matrix (Fin r) ι R) (t : R) :
    (A + t • pull P).det = A.det + t ^ r * (fromBlocks A Pᵀ P 0).det := by
  let M : Matrix ι ι R[X] := (X : R[X]) • 1 + A.map C
  have hM : Mᵀ = M := by
    rw [show M = _ + _ from rfl, transpose_add, transpose_smul, transpose_one,
      ← transpose_map, ha]
  have hn : M.det ≠ 0 := by
    intro hz
    have he : M.det.leadingCoeff = 1 := leadingCoeff_det_X_one_add_C A
    simp [hz] at he
  let g := algebraMap R[X] (FractionRing R[X])
  have hi : Function.Injective g := IsFractionRing.injective _ _
  have hu : IsUnit (M.map g).det := by
    rw [← map_det', isUnit_iff_ne_zero, map_ne_zero_iff g hi]
    exact hn
  have H : (M + C t • pull (P.map C)).det =
      M.det + C t ^ r * (fromBlocks M (P.map C)ᵀ (P.map C) 0).det := by
    apply hi
    simp only [map_det', map_add, map_pow, map_mul, Matrix.map_add g (map_add g),
      map_scaled, map_pull, fromBlocks_map, transpose_map, Matrix.map_zero g (map_zero g)]
    exact regular hr _ (by rw [← transpose_map, hM]) hu _ _
  let f : R[X] →+* R := evalRingHom 0
  have hf (a : R) : f (C a) = a := eval_C
  have hp : (P.map C).map f = P := by ext i j; exact hf _
  have hm : M.map f = A := by
    rw [show M = _ + _ from rfl, Matrix.map_add f (map_add f), map_scaled,
      show f X = 0 from eval_X, zero_smul, zero_add]
    ext i j
    exact hf _
  have h := congrArg f H
  simp only [map_det', map_add, map_pow, map_mul, Matrix.map_add f (map_add f),
    map_scaled, map_pull, fromBlocks_map, transpose_map, Matrix.map_zero f (map_zero f),
    hm, hp, hf] at h
  exact h

end TwistCompatibility.Genus2.Minors
