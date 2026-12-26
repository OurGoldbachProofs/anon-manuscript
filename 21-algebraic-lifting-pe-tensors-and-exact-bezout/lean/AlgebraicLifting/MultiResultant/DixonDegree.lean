import AlgebraicLifting.MultiResultant.DixonGrid

/-! Each entry uses exactly one coefficient of each form, so the
degree in every variable is bounded by the order of the Dixon matrix. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MultiResultant.Dixon

open EffectiveNS.Biprojective Finset MvPolynomial

variable {a b : ℕ}

theorem triple_degree (i : Index (degs a b)) (u v w : Box a b) (n : ℤ) :
    degreeOf i ((X ⟨0,u⟩ : CoeffRing (degs a b)) * X ⟨1,v⟩ * X ⟨2,w⟩ * (n : CoeffRing (degs a b))) ≤ 1 := by
  rw [← map_intCast (C : ℤ →+* CoeffRing (degs a b))]
  apply (degreeOf_mul_C_le _ _ _).trans
  apply (degreeOf_mul_le _ _ _).trans
  apply (Nat.add_le_add_right (degreeOf_mul_le _ _ _) _).trans
  rw [degreeOf_X,degreeOf_X,degreeOf_X]
  split_ifs <;> first | decide | grind

theorem entry_degree (i : Index (degs a b)) (p q : Side a b) :
    degreeOf i (matrix (X : Index (degs a b) → CoeffRing (degs a b)) p q) ≤ 1 := by
  rw [matrix, Matrix.of_apply]
  apply (degreeOf_sum_le _ _ _).trans
  refine Finset.sup_le fun u _ => ?_
  apply (degreeOf_sum_le _ _ _).trans
  refine Finset.sup_le fun v _ => ?_
  apply (degreeOf_sum_le _ _ _).trans
  exact Finset.sup_le fun w _ => triple_degree _ _ _ _ _

theorem degree_bound (a b : ℕ) (i : Index (degs a b)) :
    MvPolynomial.degreeOf i
      (matrix (MvPolynomial.X : Index (degs a b) → CoeffRing (degs a b))).det ≤ 2*a*b := by
  rw [Matrix.det_apply']
  apply (degreeOf_sum_le _ _ _).trans
  refine Finset.sup_le fun σ _ => ?_
  rw [← map_intCast (C : ℤ →+* CoeffRing (degs a b))]
  apply (degreeOf_C_mul_le _ _ _).trans
  apply (degreeOf_prod_le _ _ _).trans
  have h : (∑ _ : Side a b, (1 : ℕ)) = 2*a*b := by simp; ring
  exact (sum_le_sum fun p _ => entry_degree i (σ p) p).trans_eq h

end AlgebraicLifting.MultiResultant.Dixon
