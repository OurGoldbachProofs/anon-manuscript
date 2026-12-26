import AlgebraicLifting.Resultants.Partition
import AlgebraicLifting.Resultants.Universal

/-! Identify the correction factor with the principal submatrix on nonreduced monomials. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Resultants

open MvPolynomial Matrix Finset
variable {d : Fin 3 → ℕ} {R : Type*} [CommRing R]

def macaulayMinor (d : Fin 3 → ℕ) (f : Fin 3 → Form R) : Matrix (Relations d) (Relations d) R :=
  (macaulayMatrix d f).submatrix overlap overlap

theorem pair_entry (f : Fin 3 → Form R) (s : Rows d) (i j : Fin 3)
    (t : Layer (critical d) (d i + d j)) (h : tag (pairRow (d := d) i j t) = i) :
    macaulayMatrix d f s (pairRow i j t) =
      (f i * monomial (Finsupp.single j (d j) + t.val) 1).coeff s.val := by
  rw [macaulayMatrix, submatrix_apply, pivot, id_eq, fullMatrix_place]
  simp only [removePower,h]
  simp only [pairRow]
  rw [add_left_comm,add_tsub_cancel_left]

theorem pair_entry_eq (f : Fin 3 → Form R) (a i j : Fin 3)
    (s : Layer (critical d) (d a + d j)) (t : Layer (critical d) (d i + d j))
    (h : tag (pairRow (d := d) i j t) = i) :
    macaulayMatrix d f (pairRow a j s) (pairRow i j t) =
      (f i * monomial t.val 1).coeff (Finsupp.single a (d a) + s.val) := by
  rw [pair_entry f _ _ _ _ h]
  simp only [pairRow,coeff_mul_monomial',add_le_add_iff_left,add_tsub_add_eq_tsub_left]

theorem pair_tag_zero (j : Fin 3) (t : Layer (critical d) (d 0 + d j)) :
    tag (pairRow (d := d) 0 j t) = 0 := by
  rw [tag,ite_eq_left (pair_left _ _ _)]

theorem pair_tag_one (hd : ∀ i, 0 < d i) (t : Layer (critical d) (d 1 + d 2)) :
    tag (pairRow (d := d) 1 2 t) = 1 := by
  rw [tag,ite_eq_right (not_le.mpr (pair12_first hd _)),ite_eq_left (pair_left _ _ _)]

theorem pair_entry_vanish (hd : ∀ i, 0 < d i) (f : Fin 3 → Form R)
    (s : Layer (critical d) (d 0 + d 1)) (i : Fin 3)
    (t : Layer (critical d) (d i + d 2)) (h : tag (pairRow (d := d) i 2 t) = i) :
    macaulayMatrix d f (pairRow 0 1 s) (pairRow i 2 t) = 0 := by
  rw [pair_entry f _ _ _ _ h, coeff_mul_monomial',ite_eq_right]
  intro he
  have h₂ : d 2 ≤ (pairRow (d := d) 0 1 s).val 2 :=
    Finsupp.single_le_iff.mp ((le_self_add).trans he)
  apply no_triple hd (pairRow 0 1 s)
  intro j
  fin_cases j
  · exact pair_left _ _ _
  · exact pair_right _ _ _
  exact h₂

theorem det_opposite_blocks {ι : Type} [DecidableEq ι] [Fintype ι] (b : ι → Prop)
    (A B : Matrix ι ι R) (h₁ : ∀ i j, b i → ¬b j → A i j = 0)
    (h₂ : ∀ i j, ¬b i → b j → B i j = 0)
    (h₃ : ∀ i j, (b i ↔ b j) → A i j = B i j) : A.det = B.det := by
  classical
  let U : Matrix ι ι R := Matrix.of fun i j => if b i ↔ b j then A i j else 0
  apply Eq.trans (b := U.det)
  · apply det_agree_blocks b
    · exact fun i j hi hj => ⟨h₁ _ _ hi hj,by simp [U,hi,hj]⟩
    exact fun i j h => by simp only [U,of_apply,ite_eq_left h]
  symm
  apply det_agree_blocks (fun i => ¬ b i)
  · intro i j hi hj
    have h := not_not.mp hj
    exact ⟨h₂ _ _ hi h,by simp [U,hi,h]⟩
  intro i j h
  have he := not_iff_not.mp h
  simp only [U,of_apply,ite_eq_left he]
  exact (h₃ i j he).symm

theorem correction_eq_minor (hd : ∀ i, 0 < d i) (f : Fin 3 → Form R) :
    (correction d 2 f).det = (macaulayMinor d f).det := by
  apply det_opposite_blocks (fun s => ¬ outerPair 2 s)
  · rintro (s|(s|s)) (t|(t|t)) <;> simp [outerPair, correction_apply,marker,koszul]
  · rintro (s|(s|s)) (t|(t|t)) <;> simp [outerPair]
    · exact pair_entry_vanish hd _ _ 0 _ (pair_tag_zero _ _)
    exact pair_entry_vanish hd _ _ 1 _ (pair_tag_one hd _)
  rintro (s|(s|s)) (t|(t|t)) <;> simp [outerPair,correction_apply,marker,orientation,koszul]
  · exact (pair_entry_eq f 0 0 1 s t (pair_tag_zero _ _)).symm
  · exact (pair_entry_eq f 0 0 2 s t (pair_tag_zero _ _)).symm
  · exact (pair_entry_eq f 0 1 2 s t (pair_tag_one hd _)).symm
  · exact (pair_entry_eq f 1 0 2 s t (pair_tag_zero _ _)).symm
  exact (pair_entry_eq f 1 1 2 s t (pair_tag_one hd _)).symm

theorem macaulay_quotient (hd : ∀ i, 0 < d i) :
    (macaulayMinor d (genericForm d)).det ≠ 0 ∧
    (macaulayMatrix d (genericForm d)).det =
      (macaulayMinor d (genericForm d)).det * universalRes d hd := by
  rw [← correction_eq_minor hd]
  exact ⟨factor_ne_zero hd 2, determinant_formula hd⟩

theorem macaulay_specialize (hd : ∀ i, 0 < d i) {f : Fin 3 → Form R}
    (hf : ∀ i, (f i).IsHomogeneous (d i)) :
    (macaulayMatrix d f).det = (macaulayMinor d f).det * macaulayRes d hd f := by
  rw [← correction_eq_minor hd]
  exact specialization_formula hd hf

end AlgebraicLifting.Resultants
