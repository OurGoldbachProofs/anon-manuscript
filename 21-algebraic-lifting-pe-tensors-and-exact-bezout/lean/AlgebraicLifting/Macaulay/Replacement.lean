import AlgebraicLifting.Macaulay.Divisor

/-! Column selection can vary freely in homological degree one. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Macaulay

open MvPolynomial Matrix Finset

variable {n : ℕ} {d : Fin n → ℕ} {R : Type*} [CommRing R] {o : Order n} {b : Bool}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 500000

def rest (d : Fin n → ℕ) (o : Order n) (f : Fin n → Form n R) :=
  (pivotMinor d o false f).toSquareBlockProp (fun p => ¬ leftover p)

theorem pure_split (d : Fin n → ℕ) (o : Order n) (f : Fin n → Form n R) :
    (pivotMinor d o false f).det = (matrixFor d o f).det * (rest d o f).det := by
  have ht : (pivotMinor d o false f).toSquareBlockProp leftover =
      (matrixFor d o f).submatrix (baseEquiv d o) (baseEquiv d o) := by
    ext p q
    have e : p.val.val = emptyFlag (row p.val) := Subtype.ext (Prod.ext rfl p.property)
    change differential d false true f p.val.val (insertFirst q.val) = _
    rw [e]
    exact empty_entry f _ _ q.val q.property
  rw [twoBlockTriangular_det' _ leftover,ht,det_submatrix_equiv_self]
  · rfl
  intro p hp q hq
  have e : p.val = emptyFlag (row p) := Subtype.ext (Prod.ext rfl hp)
  rw [pivotMinor,submatrix_apply,e]
  exact empty_zero f _ _ _ hq

def alternate (o : Order n) (f : Fin n → Form n R) (c : Rows d → Flag d true) :=
  (differential d false true f).submatrix (fun p : Free d o false => p.val) (replace o c)

theorem alternate_split (o : Order n) (f : Fin n → Form n R) (c : Rows d → Flag d true) :
    (alternate o f c).det = ((columns d f).submatrix id c).det * (rest d o f).det := by
  have ht : (alternate o f c).toSquareBlockProp leftover =
      ((columns d f).submatrix id c).submatrix (baseEquiv d o) (baseEquiv d o) := by
    ext p q
    have e : p.val.val = emptyFlag (row p.val) := Subtype.ext (Prod.ext rfl p.property)
    change differential d false true f p.val.val (replace o c q.val) = _
    rw [e,replace,ite_eq_left q.property]
    rfl
  have hu : (alternate o f c).toSquareBlockProp (fun p => ¬ leftover p) = rest d o f := by
    ext p q
    change differential d false true f p.val.val (replace o c q.val) = _
    rw [replace,ite_eq_right q.property]
    rfl
  rw [twoBlockTriangular_det' _ leftover,ht,hu,det_submatrix_equiv_self]
  intro p hp q hq
  have e : p.val = emptyFlag (row p) := Subtype.ext (Prod.ext rfl hp)
  rw [alternate,submatrix_apply,e,replace,ite_eq_right hq]
  exact empty_zero f _ _ _ hq

theorem pivot_ne (d : Fin n → ℕ) (o : Order n) (b : Bool) :
    (pivotMinor d o b (genericForm d)).det ≠ 0 := by
  rw [pivot_det]
  exact mul_ne_zero (IsUnit.prod_iff.mpr fun p _ => sign_ok p).ne_zero (tiled_ne _ _ _)

theorem matrix_formula (hd : ∀ i, 0 < d i) (o : Order n) :
    (matrixFor d o (genericForm d)).det = factorPoly d o * universalRes d hd := by
  apply mul_right_cancel₀ (factor_ne_zero d 1)
  have hh := cross_formula d o 1
  change _ * factorPoly d 1 = factorPoly d o * (macaulayMatrix d (genericForm d)).det at hh
  rw [determinant_formula hd,← mul_assoc,mul_right_comm] at hh
  exact hh

def auxiliaryFactor (d : Fin n → ℕ) (o : Order n) := (tiled d o true (genericForm d)).det

theorem scaled_dvd (hd : ∀ i, 0 < d i) (o : Order n) (c : Rows d → Flag d true) :
    universalRes d hd ∣ ((columns d (genericForm d)).submatrix id c).det * auxiliaryFactor d o := by
  let f := genericForm d
  have hk : (pivotMinor d o false f).det ∣
      (alternate o f c).det * (pivotMinor d o true f).det :=
    complex_dvd _ _ (square_zero (generic_hom d) false) (evenFrame d o) (oddFrame d o) (replace o c)
  have hn := pivot_ne d o false
  rw [pure_split] at hn
  rw [pure_split,alternate_split,mul_right_comm _ (rest d o f).det] at hk
  have hh := (mul_dvd_mul_iff_right (right_ne_zero_of_mul hn)).mp hk
  rw [matrix_formula hd,pivot_det,mul_left_comm] at hh
  have hu : IsUnit (∏ p : Free d o true, columnSign (R := CoefRing d) p) :=
    IsUnit.prod_iff.mpr fun p _ => sign_ok p
  exact (hu.dvd_mul_left).mp (dvd_trans (dvd_mul_left _ _) hh)

end AlgebraicLifting.Macaulay
