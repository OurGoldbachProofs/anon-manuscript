import GraphMatroidZenithCore.LatinRotate

/-! Expand the residual color into regular boards without choosing orderings of edges. -/

noncomputable section
namespace GraphMatroidZenith
open Finset MvPolynomial

variable {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]

omit [Fintype ι] in
theorem latinCoeff_product (F : τ → LatinVars ι ℤ) (D : LatinBoard ι) :
    (∏ i, F i).coeff D = ∑ y ∈ (univ : Finset τ).piAntidiag D, ∏ i, (F i).coeff (y i) := by
  let t i := (F i).support
  let f i a := monomial a ((F i).coeff a)
  have h : (∏ i, F i) = ∏ i, ∑ a ∈ t i, f i a :=
    prod_congr rfl (fun i _ => as_sum (F i))
  rw [h, prod_univ_sum, coeff_sum]
  have he (y : τ → LatinBoard ι) :
      (∏ i, f i (y i)).coeff D =
      if ∑ i, y i = D then ∏ i, (F i).coeff (y i) else 0 := by
    have hf (i : τ) : f i (y i) = C ((F i).coeff (y i)) * monomial (y i) 1 := by
      rw [C_mul_monomial,mul_one]
    simp_rw [hf]
    rw [prod_mul_distrib, ← map_prod, ← monomial_sum_one, C_mul_monomial,mul_one,coeff_monomial]
  apply sum_congr_of_eq_on_inter
  · intro y _ hy
    simp only [mem_piAntidiag,mem_univ,implies_true,and_true] at hy
    rw [he,ite_eq_right hy]
  · intro y _ hy
    rw [Fintype.mem_piFinset] at hy
    push Not at hy
    obtain ⟨i,hi⟩ := hy
    exact prod_eq_zero (mem_univ i) (not_ne_iff.mp (mt mem_support_iff.mpr hi))
  · intro y _ hy
    rw [he,ite_eq_left (mem_piAntidiag.mp hy).1]

abbrev LatinExtra (ι : Type*) (r : ℕ) := Option (Fin r) → LatinBoard ι

def latinPieces (p m : ℕ) {r : ℕ} (y : LatinExtra ι r) :=
  latinPower ℤ m (y none) * ∏ i, latinPower ℤ p (y (some i))

theorem latinPiece_sum (D : LatinBoard ι) (p r m : ℕ) :
    latinPower ℤ (r*p+m) D =
      ∑ y ∈ (univ : Finset (Option (Fin r))).piAntidiag D, latinPieces p m y := by
  let F : Option (Fin r) → LatinVars ι ℤ :=
    fun j => (latinX ι ℤ).det ^ (if j = none then m else p)
  have h : (latinX ι ℤ).det ^ (r*p+m) = ∏ i, F i := by
    rw [Fintype.prod_option,add_comm, pow_add,mul_comm r p,pow_mul]
    simp [F]
  rw [latinPower,h,latinCoeff_product]
  apply sum_congr rfl
  intro y _
  rw [Fintype.prod_option]
  simp [F,latinPieces,latinPower]

abbrev LatinPaint (ι : Type*) [Fintype ι] [DecidableEq ι] (r : ℕ) :=
  {z : LatinTriple ι × LatinExtra ι r // z.1 ∈ latinAll ι ∧ ∑ i, z.2 i = z.1.2.2}

def latinPaintEquiv (ι : Type*) [Fintype ι] [DecidableEq ι] (r : ℕ) :
    LatinPaint ι r ≃ Σ x : ↥(latinAll ι),
      ↥((univ : Finset (Option (Fin r))).piAntidiag x.val.2.2) where
  toFun z := ⟨⟨z.val.1,z.property.1⟩,⟨z.val.2,mem_piAntidiag.mpr
    ⟨z.property.2, fun _ _ => mem_univ _⟩⟩⟩
  invFun z := ⟨(z.1.val,z.2.val),z.1.property,(mem_piAntidiag.mp z.2.property).1⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance latinPaintFintype {r : ℕ} : Fintype (LatinPaint ι r) :=
  Fintype.ofEquiv _ (latinPaintEquiv ι r).symm

theorem latinPaint_sum (p r m : ℕ) (W : LatinTriple ι → ℤ) :
    (∑ x ∈ latinAll ι, latinPower ℤ (r*p+m) x.2.2 * W x) =
      ∑ z : LatinPaint ι r, latinPieces p m z.val.2 * W z.val.1 := by
  let e := latinPaintEquiv ι r
  rw [← Equiv.sum_comp e.symm,Fintype.sum_sigma]
  rw [← sum_attach (latinAll ι)]
  apply sum_congr rfl
  intro x _
  rw [latinPiece_sum,Finset.sum_mul]
  exact (sum_attach _ (fun y => latinPieces p m y * W x.val)).symm

variable {r p m : ℕ}

theorem latinPaint_small (z : LatinPaint ι r) (e : ι × ι) :
    z.val.1.1 e + z.val.1.2.1 e + (z.val.2 none e + ∑ i, z.val.2 (some i) e) = 1 := by
  have hs := latinTriple_small ((latinAll_mem _).mp z.property.1) e
  rw [← z.property.2,Finsupp.finsetSum_apply,Fintype.sum_option] at hs
  exact hs

theorem latinPaint_piece (z : LatinPaint ι r) (i : Option (Fin r)) (e : ι × ι) :
    z.val.2 i e ≤ z.val.1.2.2 e := by
  rw [← z.property.2,Finsupp.finsetSum_apply]
  exact single_le_sum (f := fun i => z.val.2 i e) (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem latinPaint_reg {z : LatinPaint ι r} (hn : latinPieces p m z.val.2 ≠ 0) :
    LatinRegular m (z.val.2 none) ∧ ∀ i, LatinRegular p (z.val.2 (some i)) := by
  have hd (i : Option (Fin r)) (e : ι × ι) : z.val.2 i e ≤ 1 := by
    have h := latinTriple_small ((latinAll_mem _).mp z.property.1) e
    exact (latinPaint_piece z i e).trans (by omega)
  exact ⟨latinPower_regular (hd _) (left_ne_zero_of_mul hn),
    fun i => latinPower_regular (hd _) (prod_ne_zero_iff.mp
      (right_ne_zero_of_mul hn) i (mem_univ i))⟩

theorem latinCombine {z : LatinPaint ι r} (hs : LatinRegular m (z.val.2 none))
    (hp : ∀ i, LatinRegular p (z.val.2 (some i))) :
    LatinRegular (r*p+m) z.val.1.2.2 := by
  constructor
  · intro e
    have h := latinTriple_small ((latinAll_mem _).mp z.property.1) e
    omega
  · intro i
    simp only [← z.property.2,Finsupp.finsetSum_apply,Fintype.sum_option,Finsupp.add_apply,sum_add_distrib]
    rw [hs.row,sum_comm]
    simp [fun j => (hp j).row i,add_comm]
  · intro j
    simp only [← z.property.2,Finsupp.finsetSum_apply,Fintype.sum_option,Finsupp.add_apply,sum_add_distrib]
    rw [hs.col,sum_comm]
    simp [fun i => (hp i).col j,add_comm]

theorem latinPaint_total {z : LatinPaint ι r} (hn : latinPieces p m z.val.2 ≠ 0) :
    LatinRegular (r*p+m) z.val.1.2.2 :=
  latinCombine (z := z) (latinPaint_reg (z := z) hn).1 (latinPaint_reg (z := z) hn).2

theorem latinPieces_dvd [Fact p.Prime] [Nonempty ι] (z : LatinPaint ι r) :
    (p : ℤ)^r ∣ latinPieces p m z.val.2 := by
  by_cases hn : latinPieces p m z.val.2 = 0
  · simp [hn]
  apply dvd_mul_of_dvd_right
  have hg := prod_dvd_prod_of_dvd (s := univ) (fun _ : Fin r => (p : ℤ))
    (fun i => latinPower ℤ p (z.val.2 (some i)))
    (fun i _ => latinFirst ((latinPaint_reg (z := z) hn).2 i))
  simpa using hg

end GraphMatroidZenith
