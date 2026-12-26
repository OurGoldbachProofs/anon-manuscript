import Mathlib

/-! Complementary determinant comparison for two consecutive square-zero maps. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Macaulay

open MvPolynomial Matrix Finset


variable {a b E O : Type} [Fintype a] [Fintype b] [Fintype E] [Fintype O]
  [DecidableEq a] [DecidableEq b] [DecidableEq E] [DecidableEq O]
  {R : Type*} [CommRing R]

def headDet (d : Matrix E O R) (x : a ⊕ b ≃ E) (y : a ⊕ b ≃ O) :=
  (d.submatrix (x ∘ Sum.inl) (y ∘ Sum.inl)).det
def tailDet (e : Matrix O E R) (x : a ⊕ b ≃ E) (y : a ⊕ b ≃ O) :=
  (e.submatrix (y ∘ Sum.inr) (x ∘ Sum.inr)).det

omit [Fintype E] [DecidableEq E] in
theorem cross_one (d : Matrix E O R) (e : Matrix O E R) (h : d * e = 0)
    (x x' : a ⊕ b ≃ E) (y y' : a ⊕ b ≃ O) :
    headDet d x y * tailDet e x' y' * ((1 : Matrix O O R).submatrix y y').det =
    (d.submatrix (x ∘ Sum.inl) (y' ∘ Sum.inl)).det *
      (e.submatrix (y ∘ Sum.inr) (x' ∘ Sum.inr)).det := by
  let I := (1 : Matrix O O R)
  let L := fromRows (d.submatrix (x ∘ Sum.inl) id) (I.submatrix (y ∘ Sum.inr) id)
  let U := fromCols (I.submatrix id (y' ∘ Sum.inl)) (e.submatrix id (x' ∘ Sum.inr))
  have hl : (L.submatrix id y).det = headDet d x y := by
    let B := d.submatrix (x ∘ Sum.inl) (y ∘ Sum.inr)
    have he : L.submatrix id y = fromBlocks
        (d.submatrix (x ∘ Sum.inl) (y ∘ Sum.inl)) B 0 1 := by
      ext (i|i) (j|j) <;> simp [L,B,I,Matrix.one_apply]
    rw [he,det_fromBlocks_zero₂₁,det_one,mul_one]
    rfl
  have hu : (U.submatrix y' id).det = tailDet e x' y' := by
    let B := e.submatrix (y' ∘ Sum.inl) (x' ∘ Sum.inr)
    have he : U.submatrix y' id = fromBlocks 1 B 0
        (e.submatrix (y' ∘ Sum.inr) (x' ∘ Sum.inr)) := by
      ext (i|i) (j|j) <;> simp [U,B,I,Matrix.one_apply]
    rw [he,det_fromBlocks_zero₂₁,det_one,one_mul]
    rfl
  rw [← hl,← hu,mul_right_comm,← Matrix.det_mul,← Matrix.det_mul,
    submatrix_mul_equiv,submatrix_mul_equiv,Matrix.mul_one,submatrix_id_id]
  unfold L U
  rw [fromRows_mul_fromCols]
  simp only [I,← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
    Matrix.mul_one,Matrix.one_mul,h]
  exact det_fromBlocks_zero₁₂ _ _ _

omit [Fintype E] [DecidableEq E] in
theorem cross_two (d : Matrix E O R) (e : Matrix O E R) (h : d * e = 0)
    (x x' : a ⊕ b ≃ E) (y y' : a ⊕ b ≃ O) :
    tailDet d y x * headDet e y' x' * ((1 : Matrix O O R).submatrix y y').det =
    (d.submatrix (x ∘ Sum.inr) (y' ∘ Sum.inr)).det *
      (e.submatrix (y ∘ Sum.inl) (x' ∘ Sum.inl)).det := by
  let w := Equiv.sumComm b a
  have hh := cross_one d e h (w.trans x) (w.trans x') (w.trans y) (w.trans y')
  have hc := det_submatrix_equiv_self w ((1 : Matrix O O R).submatrix y y')
  rw [← hc]
  exact hh

def signChange {A : Type} [Fintype A] [DecidableEq A] (x x' : a ⊕ b ≃ A) : R :=
  ((1 : Matrix A A R).submatrix x x').det

theorem cross_both (d : Matrix E O R) (e : Matrix O E R) (h : d * e = 0) (g : e * d = 0)
    (x x' : a ⊕ b ≃ E) (y y' : a ⊕ b ≃ O) :
    headDet d x y * tailDet e x' y' * signChange y y' =
    tailDet e x y * headDet d x' y' * signChange x x' := by
  unfold signChange
  rw [cross_one d e h,cross_two e d g,mul_comm]

theorem sign_unit (x x' : a ⊕ b ≃ E) : IsUnit (signChange (R := R) x x') := by
  apply isUnit_of_dvd_one
  refine ⟨signChange x' x,?_⟩
  rw [signChange,signChange,← Matrix.det_mul,submatrix_mul_equiv,Matrix.one_mul,
    det_submatrix_equiv_self,det_one]

end AlgebraicLifting.Macaulay
