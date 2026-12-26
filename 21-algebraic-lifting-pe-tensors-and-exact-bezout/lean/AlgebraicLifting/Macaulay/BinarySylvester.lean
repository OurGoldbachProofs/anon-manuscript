import AlgebraicLifting.Macaulay.BinaryRows

/-! The binary matrix is the Sylvester matrix up to simultaneous reindexing. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Macaulay
open MvPolynomial Finset Matrix
variable {d : Fin 2 → ℕ} {R : Type*} [CommRing R]

variable {f : Fin 2 → Form 2 R}

theorem binary_entry (hf : ∀ i, (f i).IsHomogeneous (d i)) (s t : Rows d) {i : Fin 2}
    (hi : first 1 t = i) :
    macaulayMatrix d f s t =
      let k := (t.val - Finsupp.single i (d i)) 0
      if s.val 0 ∈ Set.Icc k (k + d i) then (binaryChart (f i)).coeff (s.val 0 - k) else 0 := by
  have h := hit.mp (first_mem 1 t)
  rw [hi] at h
  have he := congrArg Finsupp.degree (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h))
  rw [map_add,Finsupp.degree_single] at he
  rw [macaulayMatrix,matrixFor,Matrix.of_apply,hi,entry]
  apply binary_shift (hf i)
  exact he.trans (by simpa only [add_zero] using (layer_degree t).trans (layer_degree s).symm)

theorem binary_matrix_eq_sylvester (hd : ∀ i, 0 < d i) (hf : ∀ i, (f i).IsHomogeneous (d i)) :
    (macaulayMatrix d f).submatrix (binaryRows hd) (binaryRows hd) =
      Polynomial.sylvester (binaryChart (f 0)) (binaryChart (f 1)) (d 0) (d 1) := by
  ext a b
  induction b using Fin.addCases with
  | left j =>
    rw [submatrix_apply,binary_entry hf _ _ (binary_first_left hd j),
      Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left]
    simp [binaryRows_fst]
  | right j =>
    rw [submatrix_apply,binary_entry hf _ _ (binary_first_right hd j),
      Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right]
    simp [binaryRows_fst]

/-- With ascending shifts of the second form first, no sign correction is needed. -/
theorem quotient_binary (hd : ∀ i, 0 < d i) {P : CoefRing d}
    (hP : (macaulayMatrix d (genericForm d)).det = (macaulayMinor d (genericForm d)).det * P)
    (hf : ∀ i, (f i).IsHomogeneous (d i)) :
    specialize d f P =
      (Polynomial.sylvester (binaryChart (f 0)) (binaryChart (f 1)) (d 0) (d 1)).det := by
  rw [binary_minor_one hd,one_mul] at hP
  rw [← hP,macaulayMatrix,RingHom.map_det,RingHom.mapMatrix_apply,map_matrix,
    specialize_forms hf,← binary_matrix_eq_sylvester hd hf,det_submatrix_equiv_self]
  rfl

end AlgebraicLifting.Macaulay
