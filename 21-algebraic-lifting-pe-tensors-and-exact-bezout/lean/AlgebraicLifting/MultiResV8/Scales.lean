import AlgebraicLifting.MultiResV8.Specialization

/-! Mark the whole equation by one indeterminate. This measures its degree without cancelling distinct monomials. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MultiResV8

open MvPolynomial Finset MixedVolume MultiResultant 


variable {σ : Type} [Fintype σ]

def mark (w : σ → ℕ) : MvPolynomial σ ℤ →+* Polynomial (MvPolynomial σ ℤ) :=
  eval₂Hom (Polynomial.C.comp C) (fun a => Polynomial.C (X a) * Polynomial.X ^ w a)

theorem mark_on_monomial (w : σ → ℕ) (e : σ →₀ ℕ) (b : ℤ) :
    mark w (monomial e b) = Polynomial.C (monomial e b) * Polynomial.X ^ Finsupp.weight w e := by
  rw [mark,eval₂Hom_monomial,RingHom.comp_apply,Finsupp.prod_fintype _ _ (by simp),monomial_eq,
    Finsupp.prod_fintype _ _ (by simp),Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp)]
  simp only [mul_pow,prod_mul_distrib,← pow_mul,map_mul,map_prod,map_pow,smul_eq_mul,
    mul_assoc]
  rw [prod_pow_eq_pow_sum]
  simp only [mul_comm (w _)]

theorem marked_component (w : σ → ℕ) (p : MvPolynomial σ ℤ) (n : ℕ) :
    (mark w p).coeff n = weightedHomogeneousComponent w n p := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,Polynomial.coeff_add,hp,hq]
  | monomial e b =>
    rw [mark_on_monomial,Polynomial.coeff_C_mul_X_pow,
      weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial w e b rfl)]

theorem mark_degree (w : σ → ℕ) (p : MvPolynomial σ ℤ) :
    (mark w p).natDegree = weightedTotalDegree w p := by
  classical
  apply le_antisymm
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [marked_component]
    ext e
    rw [coeff_weightedHomogeneousComponent,AddMonoidAlgebra.coeff_zero]
    split
    · next he =>
      by_contra hc
      exact hn.not_ge (he ▸ le_weightedTotalDegree w (mem_support_iff.mpr hc))
    rfl
  refine Finset.sup_le fun e he => ?_
  by_contra! h
  have hz := Polynomial.coeff_eq_zero_of_natDegree_lt h
  rw [marked_component] at hz
  have ht := congrArg (fun a : MvPolynomial σ ℤ => a.coeff e) hz
  rw [coeff_weightedHomogeneousComponent,ite_eq_left rfl,AddMonoidAlgebra.coeff_zero] at ht
  exact mem_support_iff.mp he ht

theorem mark_nonzero (w : σ → ℕ) {p : MvPolynomial σ ℤ} (hp : p ≠ 0) : mark w p ≠ 0 := by
  classical
  intro h
  apply hp
  ext e
  have ht := congrArg (fun a : MvPolynomial σ ℤ => a.coeff e) (marked_component w p (Finsupp.weight w e))
  rw [h,Polynomial.coeff_zero,coeff_weightedHomogeneousComponent,ite_eq_left rfl] at ht
  exact ht.symm

theorem weighted_mul (w : σ → ℕ) {p q : MvPolynomial σ ℤ} (h : p*q ≠ 0) :
    weightedTotalDegree w (p*q) = weightedTotalDegree w p + weightedTotalDegree w q := by
  simp only [← mark_degree,map_mul,Polynomial.natDegree_mul (mark_nonzero _ (left_ne_zero_of_mul h))
    (mark_nonzero _ (right_ne_zero_of_mul h))]

theorem spec_degree {ι β K : Type} [Fintype ι] [Fintype β] [DecidableEq β] [Field K]
    {τ : ι → β} {d : Option ι → β → ℕ}
    (w : Index τ d → ℕ) (c : Index τ d → Polynomial K) (hc : ∀ z, (c z).natDegree ≤ w z)
    (P : CoeffRing τ d) : (spec c P).natDegree ≤ weightedTotalDegree w P := by
  conv => lhs; rw [P.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [spec,eval₂Hom_monomial,Finsupp.prod_fintype _ _ (by simp)]
  apply Polynomial.natDegree_mul_le.trans
  simp only [Int.coe_castRingHom,Polynomial.natDegree_intCast,zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans (le_trans ?_ (le_weightedTotalDegree w hm))
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp)]
  refine sum_le_sum fun a _ => ?_
  rw [Polynomial.natDegree_pow,smul_eq_mul]
  exact Nat.mul_le_mul_left _ (hc _)

end AlgebraicLifting.MultiResV8
