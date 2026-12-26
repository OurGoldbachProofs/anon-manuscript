import AlgebraicLifting.Macaulay.Matrix

/-! Binary monomials are indexed by the exponent of the first variable. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Macaulay
open MvPolynomial Finset Matrix
variable {d : Fin 2 → ℕ} {R : Type*} [CommRing R]

theorem binary_degree {k : ℕ} (s : Layer 2 k 0) : s.val 0 + s.val 1 = k := by
  have h := layer_degree s
  rwa [add_zero,Finsupp.degree_eq_sum,Fin.sum_univ_two] at h

theorem binary_ext {k : ℕ} (s t : Layer 2 k 0) (h : s.val 0 = t.val 0) : s = t := by
  apply Subtype.ext
  ext i
  fin_cases i
  · exact h
  have h' := binary_degree s
  rw [h] at h'
  exact Nat.add_left_cancel (h'.trans (binary_degree t).symm)

theorem binary_critical (hd : ∀ i, 0 < d i) : critical d + 1 = d 0 + d 1 := by
  have := hd 0
  have := hd 1
  rw [critical,Fin.sum_univ_two]
  omega

def binaryRows (hd : ∀ i, 0 < d i) : Fin (d 0 + d 1) ≃ Rows d where
  toFun j := ⟨Finsupp.equivFunOnFinite.symm ![j.val,critical d - j.val], by
    rw [mem_layers,add_zero,Finsupp.degree_eq_sum,Fin.sum_univ_two]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply,cons_val_zero,cons_val_one]
    have h := binary_critical hd
    omega⟩
  invFun s := ⟨s.val 0,by have := binary_degree s; have := binary_critical hd; omega⟩
  left_inv _ := Fin.ext (by simp)
  right_inv _ := binary_ext _ _ (by simp)

theorem binaryRows_fst (hd : ∀ i, 0 < d i) (j : Fin (d 0 + d 1)) :
    (binaryRows hd j).val 0 = j.val := by simp [binaryRows]

theorem binary_reduced (hd : ∀ i, 0 < d i) (s : Rows d) : ¬nonreduced s := by
  rw [nonreduced_iff]
  rintro ⟨i,j,hij,hi,hj⟩
  have h := binary_critical hd
  have h' := binary_degree s
  fin_cases i <;> fin_cases j <;> simp_all <;> omega

theorem binary_minor_one (hd : ∀ i, 0 < d i) (f : Fin 2 → Form 2 R) :
    (macaulayMinor d f).det = 1 := by
  have : IsEmpty {s : Rows d // nonreduced s} := ⟨fun s => binary_reduced hd _ s.property⟩
  exact Matrix.det_isEmpty

theorem binary_first_left (hd : ∀ i, 0 < d i) (j : Fin (d 0)) :
    first 1 (binaryRows hd (Fin.castAdd (d 1) j)) = 1 := by
  generalize hs : binaryRows hd (Fin.castAdd (d 1) j) = s
  have h := hit.mp (first_mem 1 s)
  have hk : s.val 0 = j.val := by rw [← hs,binaryRows_fst,Fin.val_castAdd]
  generalize first 1 s = i at h ⊢
  fin_cases i
  · exact False.elim (j.isLt.not_ge (hk ▸ h))
  rfl

theorem binary_first_right (hd : ∀ i, 0 < d i) (j : Fin (d 1)) :
    first 1 (binaryRows hd (Fin.natAdd (d 0) j)) = 0 := by
  have h : 0 ∈ hits (binaryRows hd (Fin.natAdd (d 0) j)) := by
    rw [hit,binaryRows_fst,Fin.val_natAdd]
    exact Nat.le_add_right _ _
  exact le_antisymm (first_le 1 h) (Fin.zero_le _)

/-- Dehomogenize a binary form at (X,1). -/
def binaryChart : Form 2 R →+* Polynomial R :=
  eval₂Hom Polynomial.C (fun i => if i = 0 then Polynomial.X else 1)

theorem binaryChart_monomial (a : Fin 2 →₀ ℕ) (r : R) :
    binaryChart (monomial a r) = Polynomial.C r * Polynomial.X ^ a 0 := by
  rw [binaryChart,eval₂Hom_monomial,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two]
  simp

theorem binaryChart_coeff {k : ℕ} {p : Form 2 R} (hp : p.IsHomogeneous k)
    {a : Fin 2 →₀ ℕ} (ha : a.degree = k) :
    (binaryChart p).coeff (a 0) = p.coeff a := by
  have he := expandLayer_clip k 0 p
  rw [clip_hom hp,ite_eq_left (add_zero _)] at he
  conv_lhs => rw [← he]
  rw [expandLayer,map_sum,Polynomial.finsetSum_coeff]
  let s : Layer 2 k 0 := ⟨a,mem_layers.mpr (by rw [add_zero,ha])⟩
  rw [Fintype.sum_eq_single s]
  · rw [binaryChart_monomial,Polynomial.coeff_C_mul_X_pow,ite_eq_left rfl]
  intro t ht
  rw [binaryChart_monomial,Polynomial.coeff_C_mul_X_pow]
  exact ite_eq_right fun e => ht (binary_ext t s e.symm)

theorem binary_shift {k : ℕ} {p : Form 2 R} (hp : p.IsHomogeneous k)
    (s t : Fin 2 →₀ ℕ) (he : t.degree + k = s.degree) :
    (p * monomial t 1).coeff s =
      if s 0 ∈ Set.Icc (t 0) (t 0+k) then (binaryChart p).coeff (s 0 - t 0) else 0 := by
  have h : t ≤ s ↔ s 0 ∈ Set.Icc (t 0) (t 0+k) := by
    simp only [Finsupp.le_def,Fin.forall_fin_two,Set.mem_Icc]
    simp only [Finsupp.degree_eq_sum,Fin.sum_univ_two] at he
    omega
  rw [coeff_mul_monomial']
  by_cases ht : t ≤ s
  · have he' : (s-t).degree = k := by
      apply Nat.add_left_cancel (n := t.degree)
      rw [← map_add,add_tsub_cancel_of_le ht,he]
    rw [ite_eq_left ht,ite_eq_left (h.mp ht),mul_one,← binaryChart_coeff hp he',Finsupp.tsub_apply]
  rw [ite_eq_right ht,ite_eq_right (mt h.mpr ht)]

end AlgebraicLifting.Macaulay
