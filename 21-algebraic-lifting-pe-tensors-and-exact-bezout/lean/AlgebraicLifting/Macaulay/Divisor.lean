import AlgebraicLifting.Macaulay.Universal

/-! Replacing selected columns of the complex gives a divisibility without signs. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Macaulay

open MvPolynomial Matrix Finset

variable {a b E O : Type} [Fintype a] [Fintype b] [Fintype E] [Fintype O]
  [DecidableEq a] [DecidableEq b] [DecidableEq E] [DecidableEq O]
  {R : Type*} [CommRing R]


omit [Fintype E] [DecidableEq E] in
theorem complex_dvd (d : Matrix E O R) (e : Matrix O E R) (h : d * e = 0)
    (x : a ⊕ b ≃ E) (y : a ⊕ b ≃ O) (c : a → O) :
    headDet d x y ∣ (d.submatrix (x ∘ Sum.inl) c).det * tailDet e x y := by
  let I := (1 : Matrix O O R)
  let L := fromRows (d.submatrix (x ∘ Sum.inl) id) (I.submatrix (y ∘ Sum.inr) id)
  let U := fromCols (I.submatrix id c) (e.submatrix id (x ∘ Sum.inr))
  have hl : (L.submatrix id y).det = headDet d x y := by
    let B := d.submatrix (x ∘ Sum.inl) (y ∘ Sum.inr)
    have he : L.submatrix id y = fromBlocks
        (d.submatrix (x ∘ Sum.inl) (y ∘ Sum.inl)) B 0 1 := by
      ext (i|i) (j|j) <;> simp [L,B,I,Matrix.one_apply]
    rw [he,det_fromBlocks_zero₂₁,det_one,mul_one]
    rfl
  refine ⟨(U.submatrix y id).det, ?_⟩
  rw [← hl,← Matrix.det_mul,submatrix_mul_equiv,submatrix_id_id]
  unfold L U
  rw [fromRows_mul_fromCols]
  simp only [I,← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,Matrix.mul_one,Matrix.one_mul,h]
  exact (det_fromBlocks_zero₁₂ _ _ _).symm

variable {n : ℕ} {d : Fin n → ℕ}
set_option synthInstance.maxSize 1024

def emptyFlag (s : Rows d) : Flag d false := ⟨(s,∅),empty_subset _,rfl⟩

def columns (d : Fin n → ℕ) (f : Fin n → Form n R) :=
  (differential d false true f).submatrix emptyFlag id

def replace (o : Order n) (c : Rows d → Flag d true) (p : Free d o false) : Flag d true :=
  if leftover p then c (row p) else insertFirst p

theorem empty_entry (f : Fin n → Form n R) (s : Rows d) (o : Order n) (q : Free d o false)
    (h : leftover q) : columns d f s (insertFirst q) = matrixFor d o f s (row q) := by
  have e : marks q = ∅ := h
  change (∑ i, if i ∈ insert (first o (row q)) (marks q) ∧
    (∅ : Finset (Fin n)) = (insert (first o (row q)) (marks q)).erase i then
    orientation (insert (first o (row q)) (marks q)) i * entry f i s (row q) else 0) = _
  rw [Fintype.sum_eq_single (first o (row q)),e]
  · simp [orientation,matrixFor,filter_singleton]
  exact fun i hi => by simp [e,hi]

theorem empty_zero (f : Fin n → Form n R) (s : Rows d) (o : Order n) (q : Free d o false)
    (h : ¬leftover q) : columns d f s (insertFirst q) = 0 := by
  rw [columns,submatrix_apply,id_eq,differential,of_apply]
  apply sum_eq_zero
  intro i _
  rw [boundaryStep]
  apply ite_eq_right
  intro he
  have ha := card_erase_add_one he.1
  change #((insert (first o (row q)) (marks q)).erase i) + 1 =
    #(insert (first o (row q)) (marks q)) at ha
  rw [← show (∅ : Finset (Fin n)) = (insert (first o (row q)) (marks q)).erase i from he.2,
    card_empty,card_insert_of_notMem q.property] at ha
  exact h (show marks q = ∅ from card_eq_zero.mp (Nat.add_right_cancel ha.symm))

end AlgebraicLifting.Macaulay
