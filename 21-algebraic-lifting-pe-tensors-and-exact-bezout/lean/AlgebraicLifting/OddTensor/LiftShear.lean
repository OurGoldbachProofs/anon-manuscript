import AlgebraicLifting.OddTensor.LiftDirection

/-! # Constant congruences and the two parts of an admissible pencil -/

noncomputable section

namespace AlgebraicLifting.OddTensor.Lift

open Polynomial Matrix

variable {p n : ℕ} [Fact p.Prime]

structure Admissible (H K : Square n (ZMod p)[X]) : Prop where
  symm : H.IsSymm
  skew : IsSkew K
  test : Universal Alternating (H + K)

theorem admissible_split (hp : 3 ≤ p) {L : Square n (ZMod p)[X]}
    (h : Universal Alternating L) : Admissible (sym L) (skew L) :=
  ⟨sym_isSymm L, skew_isSkew L, by rw [sym_add_skew hp]; exact h⟩

theorem skew_diag (hp : 3 ≤ p) {K : Square n (ZMod p)[X]} (h : IsSkew K) (i : Fin n) :
    K i i = 0 := by
  have he := eq_neg_iff_add_eq_zero.mp (h i i)
  rw [← two_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (two_ne hp)

theorem alternating_congruence {L : Square n (ZMod p)[X]} (h : Universal Alternating L)
    (U V : Square n (ZMod p)) (hu : U * V = 1) (hd : U.det = 1) :
    Universal Alternating (U.map C * L * (U.map C)ᵀ) := by
  intro A hA
  let B := V * A * Vᵀ
  have ha : Aᵀ = -A := Matrix.ext hA
  have hb : Bᵀ = -B := by
    rw [show B = V * A * Vᵀ from rfl, transpose_mul, transpose_mul, transpose_transpose,
      ha, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  have ht : derivative (B.map C + L).det = 0 := h _ (fun i j => congrArg (fun T => T i j) hb)
  have e : U * B * Uᵀ = A := by
    rw [show B = V * A * Vᵀ from rfl, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hu, Matrix.one_mul, Matrix.mul_assoc, ← transpose_mul, hu, transpose_one, Matrix.mul_one]
  have ef := congrArg (C.mapMatrix) e
  rw [map_mul, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
    RingHom.mapMatrix_apply, transpose_map] at ef
  rw [← ef, ← Matrix.add_mul, ← Matrix.mul_add, det_mul, det_mul, det_transpose,
    show (U.map C).det = 1 from ((C.map_det U).symm.trans (by rw [hd, map_one])),
    one_mul, mul_one, ht]

def shear (i j : Fin n) (t : ZMod p) (M : Square n (ZMod p)[X]) :=
  transvection i j (C t) * M * transvection j i (C t)

theorem shear_map (i j : Fin n) (t : ZMod p) (M : Square n (ZMod p)[X]) :
    shear i j t M =
      (transvection i j t).map C * M * ((transvection i j t).map C)ᵀ := by
  have he : (transvection i j t).map C = transvection i j (C t) := by
    ext a b
    simp [transvection, Matrix.one_apply, Matrix.single_apply, apply_ite C]
  rw [he, shear, transvection, transpose_add, transpose_one, transpose_single]
  rfl

theorem Admissible.shear_test {H K : Square n (ZMod p)[X]} (h : Admissible H K)
    {i j : Fin n} (hij : i ≠ j) (t : ZMod p) :
    Admissible (shear i j t H) (shear i j t K) := by
  rw [shear_map, shear_map]
  constructor
  · unfold Matrix.IsSymm
    rw [transpose_mul, transpose_mul, transpose_transpose, h.symm.eq, Matrix.mul_assoc]
  · have hk : Kᵀ = -K := Matrix.ext h.skew
    intro a b
    let U := (transvection i j t).map C
    change (U * K * Uᵀ)ᵀ a b = -(U * K * Uᵀ) a b
    rw [transpose_mul, transpose_mul, transpose_transpose, hk, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc, Matrix.neg_apply]
  · rw [← Matrix.add_mul, ← Matrix.mul_add]
    exact alternating_congruence h.test _ (transvection i j (-t))
      (by rw [transvection_mul_transvection_same _ _ hij, add_neg_cancel, transvection_zero])
      (det_transvection_of_ne i j hij _)

theorem shear_fixed {i j a b : Fin n} (t : ZMod p) (M : Square n (ZMod p)[X])
    (ha : a ≠ i) (hb : b ≠ i) : shear i j t M a b = M a b := by
  simp [shear, ha, hb]

theorem shear_row {i j b : Fin n} (t : ZMod p) (M : Square n (ZMod p)[X])
    (hb : b ≠ i) : shear i j t M i b = M i b + C t * M j b := by
  simp [shear, hb]

theorem shear_col {i j a : Fin n} (t : ZMod p) (M : Square n (ZMod p)[X])
    (ha : a ≠ i) : shear i j t M a i = M a i + C t * M a j := by
  simp [shear, ha]

theorem shear_diag (i j : Fin n) (t : ZMod p) (M : Square n (ZMod p)[X]) :
    shear i j t M i i = M i i + C t * M j i + C t * (M i j + C t * M j j) := by
  simp [shear]

end AlgebraicLifting.OddTensor.Lift
