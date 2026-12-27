import ListEdgeColoringPfaffianAndBurnsideSystems.LecWideLift

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec

namespace Tail

variable {m r : ℕ}

noncomputable def expand (m r : ℕ) : MvPolynomial (Fin m) ℚ →+* MvPolynomial (Wide.Y m r) ℚ :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i => ∑ j : Fin r, MvPolynomial.X (i,j))

def selector (e : Wide.Y m r) (i : Fin m) : ℚ := if e.1 = i then 1 else 0

theorem column (i : Fin m) :
    Apolar.affine (fun _ => 0) (selector (r := r)) i =
      ∑ j : Fin r, MvPolynomial.X (i,j) := by
  rw [Apolar.affine, map_zero, zero_add, Fintype.sum_prod_type, Fintype.sum_eq_single i]
  · simp [selector]
  intro j hj
  simp [selector,hj]

theorem row (m r : ℕ) :
    (∏ y : Wide.Y m r, ∑ i, MvPolynomial.C (selector y i) * MvPolynomial.X i) =
      ∏ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) ℚ) ^ r := by
  have he (y : Wide.Y m r) :
      (∑ i, MvPolynomial.C (selector y i) * MvPolynomial.X i) = MvPolynomial.X y.1 := by
    rw [Fintype.sum_eq_single y.1]
    · simp [selector]
    intro i hi
    simp [selector,Ne.symm hi]
  simp only [he,Fintype.prod_prod_type]
  simp

theorem polar_monomial (a : Fin m →₀ ℕ) (b : ℚ) :
    (expand m r (MvPolynomial.monomial a b)).coeff (Sign.squarefree (Wide.Y m r)) =
    (MvPolynomial.monomial a b).coeff (r • Sign.squarefree (Fin m)) * (r.factorial : ℚ) ^ m := by
  rw [expand,MvPolynomial.eval₂Hom_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    MvPolynomial.coeff_C_mul]
  have he := Apolar.duality (Finset.univ : Finset (Wide.Y m r)) a
    (fun _ => 0) selector
  rw [Apolar.indicator_univ,row,Apolar.pair_product] at he
  simp only [Apolar.block,column] at he
  rw [he,MvPolynomial.coeff_monomial]
  split
  next h =>
    subst a
    simp [Finsupp.smul_apply,Nat.descFactorial_self]
  next h =>
    obtain ⟨i,hi⟩ : ∃ i, a i ≠ r := by
      by_contra! hn
      exact h (by ext i; simp [Finsupp.smul_apply, hn])
    have he' : (a i).descFactorial r = 0 ∨ 0 < a i - r := by
      rw [Nat.descFactorial_eq_zero_iff_lt]; omega
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by
      rcases he' with h₁|h₁
      · rw [h₁,Nat.cast_zero,zero_mul]
      rw [zero_pow h₁.ne',mul_zero]),mul_zero,zero_mul]

theorem polar (P : MvPolynomial (Fin m) ℚ) :
    (expand m r P).coeff (Sign.squarefree (Wide.Y m r)) =
      P.coeff (r • Sign.squarefree (Fin m)) * (r.factorial : ℚ) ^ m := by
  rw [MvPolynomial.as_sum P,map_sum,MvPolynomial.coeff_sum,MvPolynomial.coeff_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => polar_monomial i _

end Tail

end Lec
