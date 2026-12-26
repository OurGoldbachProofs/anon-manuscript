import AlgebraicLifting.MultiResV8.Gcd

/-! Homogeneity in each equation, integral coefficient interpretation and scaling over arbitrary commutative rings. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MultiResV8

open MvPolynomial Finset MixedVolume MultiResultant 


variable {σ : Type} [Fintype σ]

theorem marked_weight {w : σ → ℕ} {p : MvPolynomial σ ℤ} {n : ℕ}
    (hp : p ≠ 0) (h : p.IsWeightedHomogeneous w n) :
    (mark w p).natTrailingDegree = (mark w p).natDegree := by
  have he (k : ℕ) (hk : (mark w p).coeff k ≠ 0) : k = n := by
    by_contra hn
    apply hk
    rw [marked_component,weightedHomogeneousComponent_of_mem h,ite_eq_right hn]
  exact (he _ (Polynomial.trailingCoeff_ne_zero.mpr (mark_nonzero _ hp))).trans
    (he _ (Polynomial.leadingCoeff_ne_zero.mpr (mark_nonzero _ hp))).symm

theorem factor_hom {w : σ → ℕ} {p q : MvPolynomial σ ℤ} {n : ℕ}
    (hpq : p*q ≠ 0) (h : (p*q).IsWeightedHomogeneous w n) :
    p.IsWeightedHomogeneous w (p.weightedTotalDegree w) := by
  classical
  have hp := mark_nonzero w (left_ne_zero_of_mul hpq)
  have hq := mark_nonzero w (right_ne_zero_of_mul hpq)
  have he := marked_weight hpq h
  rw [map_mul,Polynomial.natTrailingDegree_mul hp hq,Polynomial.natDegree_mul hp hq] at he
  have hq' := Polynomial.natTrailingDegree_le_natDegree (mark w q)
  intro e hu
  have ht : (mark w p).coeff (Finsupp.weight w e) ≠ 0 := by
    intro hz
    have hk := congrArg (fun a : MvPolynomial σ ℤ => a.coeff e) hz
    rw [marked_component,coeff_weightedHomogeneousComponent,ite_eq_left rfl,
      AddMonoidAlgebra.coeff_zero] at hk
    exact hu hk
  have hb := Polynomial.natTrailingDegree_le_of_ne_zero ht
  have hc := Polynomial.le_natDegree_of_ne_zero ht
  rw [← mark_degree]
  omega

variable {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β]
  {τ : ι → β} {d : Option ι → β → ℕ}

open scoped Classical

theorem multiprojective_homogeneous (hd : ∀ i j, 0 < d i j) (h : Meets τ d)
    (i : Option ι) : (resultant τ d h).IsWeightedHomogeneous (weight i) (intersection τ d i) := by
  obtain ⟨e,he,_⟩ := minimal_minor (τ := τ) (d := d) (params ι β ℚ) i
  have hn : fullMinor e ≠ 0 := fun hz => he ((congrArg _ hz).trans (map_zero _))
  obtain ⟨q,hq⟩ := resultant_dvd_minor hd h e
  have hh := minor_hom i e
  rw [hq] at hn hh
  have hs := factor_hom hn hh
  rw [multiprojective_degree hd h] at hs
  exact hs

theorem degree_integral (hd : ∀ i j, 0 < d i j) (i : Option ι) :
    (↑((resultant τ d (meets_of_pos fun k j => hd (some k) j)).weightedTotalDegree (weight i)) : ℤ) =
      (∏ k, ∑ j, C (d (remaining i k) j : ℤ) * X j).coeff (blockPowers τ) := by
  rw [multiprojective_degree hd]
  let φ := Nat.castRingHom ℤ
  change φ _ = _
  rw [← coeff_map]
  simp [φ]

theorem scale_row {R : Type} [CommRing R] (hd : ∀ i j, 0 < d i j) (h : Meets τ d)
    (i : Option ι) (c : Index τ d → R) (z : R) :
    spec (fun a => if a.1 = i then z * c a else c a) (resultant τ d h) =
      z ^ intersection τ d i * spec c (resultant τ d h) := by
  have hs := multiprojective_homogeneous hd h i
  generalize resultant τ d h = p at hs ⊢
  induction hs using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero,map_zero,mul_zero]
  | add p q _ _ hp hq => rw [map_add,map_add,hp,hq,mul_add]
  | monomial e b he =>
    rw [spec,spec,eval₂Hom_monomial,eval₂Hom_monomial,mul_left_comm (z ^ _)]
    congr 1
    rw [← he,Finsupp.weight_apply,Finsupp.sum,← prod_pow_eq_pow_sum,
      Finsupp.prod,Finsupp.prod,← prod_mul_distrib]
    refine prod_congr rfl fun a _ => ?_
    by_cases ha : a.1 = i <;> simp [ha,weight,mul_pow]

end AlgebraicLifting.MultiResV8
