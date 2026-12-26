import AlgebraicLifting.Macaulay.Triangular

/-! The power specialization removes the two basis signs from the determinant comparison. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Macaulay

open MvPolynomial Matrix Finset

variable {n : ℕ} {d : Fin n → ℕ} {R : Type*} [CommRing R] {o : Order n} {b : Bool}

abbrev evenSwap (d : Fin n → ℕ) (o t : Order n) :=
  (Equiv.sumCongr (orderEquiv d o t false) (orderEquiv d o t true)).trans (evenFrame d t)
abbrev oddSwap (d : Fin n → ℕ) (o t : Order n) :=
  (Equiv.sumCongr (orderEquiv d o t false) (orderEquiv d o t true)).trans (oddFrame d t)

def changeFactor (d : Fin n → ℕ) (o t : Order n) : R :=
  ((∏ p : Free d o false, columnSign p) * (∏ p : Free d t true, columnSign p)) *
    signChange (oddFrame d o) (oddSwap d o t)

def changeFactor' (d : Fin n → ℕ) (o t : Order n) : R :=
  ((∏ p : Free d o true, columnSign p) * (∏ p : Free d t false, columnSign p)) *
    signChange (evenFrame d o) (evenSwap d o t)

set_option maxHeartbeats 600000 in
theorem oriented {f : Fin n → Form n R} (hf : ∀ i, (f i).IsHomogeneous (d i)) (o t : Order n) :
    changeFactor d o t * ((tiled d o false f).det * (tiled d t true f).det) =
    changeFactor' d o t * ((tiled d o true f).det * (tiled d t false f).det) := by
  have h := cross_both _ _ (square_zero hf false) (square_zero hf true)
    (evenFrame d o) (evenSwap d o t) (oddFrame d o) (oddSwap d o t)
  change (pivotMinor d o false f).det *
    ((pivotMinor d t true f).submatrix (orderEquiv d o t true) (orderEquiv d o t true)).det *
      signChange (oddFrame d o) (oddSwap d o t) =
    (pivotMinor d o true f).det *
    ((pivotMinor d t false f).submatrix (orderEquiv d o t false) (orderEquiv d o t false)).det *
      signChange (evenFrame d o) (evenSwap d o t) at h
  rw [det_submatrix_equiv_self,det_submatrix_equiv_self,pivot_det,pivot_det,pivot_det,pivot_det] at h
  unfold changeFactor changeFactor'
  convert h using 1 <;> ring

theorem comparison {x y u v s t : R} (hs : IsUnit s)
    (he : s * (x * y) = t * (u * v))
    (h : s = t) : x * y = u * v := by
  subst t
  exact hs.mul_left_cancel he

theorem factor_unit (d : Fin n → ℕ) (o t : Order n) : IsUnit (changeFactor (R := R) d o t) := by
  unfold changeFactor
  apply IsUnit.mul _ (sign_unit _ _)
  apply IsUnit.mul <;> apply IsUnit.prod_iff.mpr <;> exact fun p _ => sign_ok p

theorem tiled_cross {f : Fin n → Form n R} (hf : ∀ i, (f i).IsHomogeneous (d i)) (o t : Order n) :
    (tiled d o false f).det * (tiled d t true f).det =
    (tiled d o true f).det * (tiled d t false f).det := by
  have h := oriented (R := R) (powers_hom d) o t
  simp only [tiled_powers,det_one,mul_one] at h
  exact comparison (factor_unit _ _ _) (oriented hf o t) h

end AlgebraicLifting.Macaulay
