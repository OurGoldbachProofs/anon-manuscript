import GraphMatroidZenithCore.LatinRows
import GraphMatroidUltimateCore.LatinMinor

/-! Differentiate one distinguished edge in a power of the determinant. -/

noncomputable section
namespace GraphMatroidZenith

open MvPolynomial Finset Matrix

variable {ι R : Type*} [CommRing R]

def latinX (ι R : Type*) [CommRing R] : Matrix ι ι (LatinVars ι R) :=
  Matrix.of (fun i j => X (i,j))

def latinMatrix (R : Type*) [CommRing R] (d : ι × ι →₀ ℕ) : Matrix ι ι R :=
  Matrix.of (fun i j => (d (i,j) : R))

variable [Fintype ι] [DecidableEq ι]

structure LatinRegular (k : ℕ) (d : ι × ι →₀ ℕ) : Prop where
  simple : ∀ e, d e ≤ 1
  row : ∀ i, ∑ j, d (i,j) = k
  col : ∀ j, ∑ i, d (i,j) = k

def latinPower (R : Type*) [CommRing R] (k : ℕ) (d : ι × ι →₀ ℕ) : R :=
  ((latinX ι R).det ^ k).coeff d

def latinPerm (σ : Equiv.Perm ι) : ι × ι →₀ ℕ :=
  ∑ j, Finsupp.single (σ j,j) 1

omit [DecidableEq ι] in
theorem latinPerm_apply (σ : Equiv.Perm ι) (a b : ι) [DecidableEq ι] :
    latinPerm σ (a,b) = if σ b = a then 1 else 0 := by
  simp [latinPerm, Finsupp.finsetSum_apply, Finsupp.single_apply, and_comm, ite_and]

omit [DecidableEq ι] in
theorem latinPerm_le (σ : Equiv.Perm ι) (d : ι × ι →₀ ℕ) :
    latinPerm σ ≤ d ↔ ∀ j, 1 ≤ d (σ j,j) := by
  classical
  constructor
  · intro h j
    simpa [latinPerm_apply] using h (σ j,j)
  · rintro h ⟨i,j⟩
    rw [latinPerm_apply]
    split
    · subst i
      exact h j
    · omega

omit [DecidableEq ι] in
theorem latinPerm_sub {σ : Equiv.Perm ι} {k : ℕ} {d : ι × ι →₀ ℕ}
    (hd : LatinRegular k d) (hs : latinPerm σ ≤ d) :
    LatinRegular (k - 1) (d - latinPerm σ) := by
  classical
  constructor
  · intro e
    rw [Finsupp.tsub_apply]
    exact (Nat.sub_le _ _).trans (hd.simple e)
  · intro i
    simp only [Finsupp.tsub_apply]
    rw [sum_tsub_distrib _ fun j _ => hs (i,j), hd.row]
    simp only [latinPerm_apply, ← Equiv.eq_symm_apply]
    simp
  · intro j
    simp only [Finsupp.tsub_apply]
    rw [sum_tsub_distrib _ fun i _ => hs (i,j), hd.col]
    simp [latinPerm_apply]

theorem latinPerm_det :
    (latinX ι R).det = ∑ σ : Equiv.Perm ι,
      monomial (latinPerm σ) (↑(Equiv.Perm.sign σ : ℤ) : R) := by
  rw [det_apply']
  apply sum_congr rfl
  intro σ _
  have h : (∏ i, latinX ι R (σ i) i) =
      (monomial (latinPerm σ) 1 : LatinVars ι R) :=
    (monomial_sum_one univ (fun i => Finsupp.single (σ i,i) 1)).symm
  rw [h, ← map_intCast (MvPolynomial.C (σ := ι × ι) (R := R)),
    C_mul_monomial, mul_one]

theorem latinPerm_test {d : ι × ι →₀ ℕ} (hd : ∀ e, d e ≤ 1)
    (a b : ι) (he : d (a,b) = 1) (σ : Equiv.Perm ι) :
    (∏ j, ((latinMatrix R d).updateRow a (Pi.single b 1)) (σ j) j) =
      if latinPerm σ ≤ d then (latinPerm σ (a,b) : R) else 0 := by
  by_cases ha : σ b = a
  · rw [latinPerm_apply, ite_eq_left ha, Nat.cast_one]
    by_cases hs : latinPerm σ ≤ d
    · rw [ite_eq_left hs]
      apply prod_eq_one
      intro j _
      have h := (latinPerm_le σ d).mp hs j
      have hj := le_antisymm (hd _) h
      simp [updateRow_apply, Pi.single_apply, latinMatrix, ← ha, hj]
      exact fun h e => (e h).elim
    · rw [ite_eq_right hs]
      rw [latinPerm_le] at hs
      push Not at hs
      obtain ⟨j,hj⟩ := hs
      have hj' : j ≠ b := by
        rintro rfl
        rw [ha, he] at hj
        exact lt_irrefl _ hj
      apply prod_eq_zero (mem_univ j)
      simp [updateRow_apply, ← ha, hj', latinMatrix, show d (σ j,j) = 0 by omega]
  · simp only [latinPerm_apply, ite_eq_right ha, Nat.cast_zero, ite_self]
    apply prod_eq_zero (mem_univ (σ.symm a))
    have h : σ.symm a ≠ b := by
      intro h
      exact ha (by rw [← h]; simp)
    simp [h]

omit [DecidableEq ι] [Fintype ι] in
theorem latinEulerEdge (e : ι × ι) (P : LatinVars ι R) (d : ι × ι →₀ ℕ) :
    (X e * pderiv e P).coeff d = (d e : R) * P.coeff d := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add f g h k => simp [mul_add, h, k]
  | monomial m r =>
    rw [X_mul_pderiv_monomial, MvPolynomial.coeff_smul, nsmul_eq_mul, coeff_monomial]
    by_cases h : m = d <;> simp [h]

theorem latinDerivative (k : ℕ) (d : ι × ι →₀ ℕ) (a b : ι)
    (he : d (a,b) = 1) :
    latinPower R k d = (k : R) *
      ∑ σ : Equiv.Perm ι, if latinPerm σ ≤ d then
        latinPower R (k-1) (d - latinPerm σ) *
        (↑(Equiv.Perm.sign σ : ℤ) * (latinPerm σ (a,b) : R)) else 0 := by
  let P := (latinX ι R).det
  have h : X (a,b) * pderiv (a,b) (P ^ k) =
      C (↑k : R) * (P ^ (k-1) * (X (a,b) * pderiv (a,b) P)) := by
    rw [pderiv_pow, C_eq_natCast]
    ring
  have hc := congrArg (fun Q : LatinVars ι R => Q.coeff d) h
  rw [latinEulerEdge, he, Nat.cast_one, one_mul, coeff_C_mul] at hc
  refine hc.trans ?_
  congr 1
  have hm : X (a,b) * pderiv (a,b) P =
      ∑ σ : Equiv.Perm ι, monomial (latinPerm σ)
        (↑(Equiv.Perm.sign σ : ℤ) * (latinPerm σ (a,b) : R)) := by
    unfold P
    rw [latinPerm_det, map_sum, Finset.mul_sum]
    apply sum_congr rfl
    intro σ _
    rw [X_mul_pderiv_monomial, nsmul_eq_mul, ← C_eq_natCast, C_mul_monomial, mul_comm]
  rw [hm, Finset.mul_sum, coeff_sum]
  exact sum_congr rfl (fun σ _ => coeff_mul_monomial' _ _ _ _)

end GraphMatroidZenith
