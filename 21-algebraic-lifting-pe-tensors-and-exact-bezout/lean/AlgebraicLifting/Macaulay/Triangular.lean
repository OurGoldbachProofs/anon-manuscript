import AlgebraicLifting.Macaulay.Pairing

/-! Only the diagonal blocks contribute. Mark sets strictly descend under a non-pivot deletion. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Macaulay

open MvPolynomial Matrix Finset

variable {n : ℕ} {d : Fin n → ℕ} {R : Type*} [CommRing R] {o : Order n} {b : Bool}

theorem triangular_det {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → ℕ)
    (A B : Matrix ι ι R)
    (h : ∀ i j, A i j ≠ 0 → w i ≤ w j) (g : ∀ i j, B i j ≠ 0 → w i ≤ w j)
    (e : ∀ i j, w i = w j → A i j = B i j) : A.det = B.det := by
  rw [det_apply',det_apply']
  apply sum_congr rfl
  intro σ _
  congr 1
  by_cases hs : ∀ i, w (σ i) ≤ w i
  · apply prod_congr rfl
    intro i _
    apply e
    apply (hs i).eq_of_not_lt
    intro hlt
    exact (Equiv.sum_comp σ w).not_lt (sum_lt_sum (fun j _ => hs j) ⟨i,mem_univ _,hlt⟩)
  push Not at hs
  obtain ⟨i,hi⟩ := hs
  rw [prod_eq_zero (f := fun j => A (σ j) j) (mem_univ i) (by_contra fun ha =>
    hi.not_ge (h _ _ ha)),prod_eq_zero (f := fun j => B (σ j) j) (mem_univ i) (by_contra fun hb =>
    hi.not_ge (g _ _ hb))]

def weight (o : Order n) (T : Finset (Fin n)) := ∑ i ∈ T, (o i).val

theorem drop_weight (p : Free d o b) {i : Fin n} (hi : i ∈ marks p) :
    weight o ((insert (first o (row p)) (marks p)).erase i) < weight o (marks p) := by
  have hs := first_le o (p.val.property.1 hi)
  have hlt : (o (first o (row p))).val < (o i).val :=
    Fin.lt_def.mp (lt_of_le_of_ne hs (fun he => by
      rw [← o.injective he] at hi
      exact p.property hi))
  have hc := sum_erase_add (insert (first o (row p)) (marks p)) (fun j => (o j).val)
    (mem_insert_of_mem hi)
  rw [sum_insert p.property] at hc
  unfold weight
  unfold marks row at *
  omega

def tiled (d : Fin n → ℕ) (o : Order n) (b : Bool) (f : Fin n → Form n R) :
    Matrix (Free d o b) (Free d o b) R :=
  Matrix.of fun p q => if marks p = marks q then matrixFor d o f (row p) (row q) else 0

def columnSign (p : Free d o b) : R :=
  orientation (insert (first o (row p)) (marks p)) (first o (row p))

theorem pivot_diag (f : Fin n → Form n R) (p q : Free d o b)
    (h : weight o (marks q) ≤ weight o (marks p)) :
    pivotMinor d o b f p q = columnSign q * tiled d o b f p q := by
  rw [pivotMinor,submatrix_apply,differential,of_apply,Fintype.sum_eq_single (first o (row q))]
  · change (if first o (row q) ∈ insert (first o (row q)) (marks q) ∧
        marks p = (insert (first o (row q)) (marks q)).erase (first o (row q)) then
        columnSign q * matrixFor d o f (row p) (row q) else 0) = _
    simp only [mem_insert_self,true_and,erase_insert q.property,tiled,of_apply,mul_ite,mul_zero]
  intro i hi
  unfold boundaryStep
  split_ifs with he
  · have ha := (mem_insert.mp he.1).resolve_left hi
    have hb : marks p = (insert (first o (row q)) (marks q)).erase i := he.2
    rw [hb] at h
    exact False.elim ((drop_weight q ha).not_ge h)
  rfl

theorem tiled_same {f : Fin n → Form n R} {p q : Free d o b} (h : tiled d o b f p q ≠ 0) :
    marks p = marks q := by
  by_contra he
  exact h (ite_eq_right he)

theorem sign_ok (p : Free d o b) : IsUnit (columnSign (R := R) p) :=
  IsUnit.pow _ (isUnit_one.neg)

theorem pivot_det (d : Fin n → ℕ) (o : Order n) (b : Bool) (f : Fin n → Form n R) :
    (pivotMinor d o b f).det =
      (∏ p : Free d o b, columnSign p) * (tiled d o b f).det := by
  rw [← det_mul_row]
  apply triangular_det (fun p => weight o (marks p))
  · intro p q h
    by_contra! hlt
    rw [pivot_diag f _ _ hlt.le] at h
    have := tiled_same (right_ne_zero_of_mul h)
    exact hlt.ne (congrArg _ this.symm)
  · exact fun _ _ h => (congrArg (weight o) (tiled_same (right_ne_zero_of_mul h))).le
  exact fun _ _ h => pivot_diag _ _ _ h.ge

theorem tiled_powers (d : Fin n → ℕ) (o : Order n) (b : Bool) :
    tiled d o b (powers d : Fin n → Form n R) = 1 := by
  ext p q
  rw [tiled,of_apply,matrix_powers,Matrix.one_apply,Matrix.one_apply]
  split_ifs <;> first | rfl | grind [free_ext]

end AlgebraicLifting.Macaulay
