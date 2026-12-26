import AlgebraicLifting.MultiResultant.Prime
import AlgebraicLifting.MultiResultant.Pencil

/-! Each linear factor evaluates a univariate polynomial of degree at most the dimension of its block. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MultiResV8

open MvPolynomial Finset MixedVolume MultiResultant 


variable {ι β I K : Type} [Fintype ι] [Fintype β] [Fintype I] [DecidableEq β] [Field K]

abbrev dimB (τ : ι → β) (j : β) := Fintype.card {u // τ u = j}

abbrev Poly (_τ : ι → β) (K : Type) [Field K] :=
  MvPolynomial (β ⊕ ι) K

def lower (τ : ι → β) (j : β) (x : β ⊕ ι → K) : Polynomial K :=
  ∑ k : {u // τ u = j}, Polynomial.C (x (.inr k.val)) *
    Polynomial.X ^ (Fintype.equivFin _ k).val

def readBlock (τ : ι → β) (j : β) (x : β ⊕ ι → K) : Polynomial K :=
  Polynomial.C (x (.inl j)) * Polynomial.X ^ dimB τ j + lower τ j x

omit [Fintype β] in
theorem read_coeff (τ : ι → β) (j : β) (x : β ⊕ ι → K) (u : {u // τ u = j}) :
    (readBlock τ j x).coeff (Fintype.equivFin _ u).val = x (.inr u.val) := by
  rw [readBlock,Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow,ite_eq_right
    (Fin.isLt (Fintype.equivFin _ u)).ne,zero_add,lower,Polynomial.finsetSum_coeff]
  rw [Fintype.sum_eq_single u,Polynomial.coeff_C_mul_X_pow,ite_eq_left rfl]
  intro v hv
  rw [Polynomial.coeff_C_mul_X_pow,ite_eq_right]
  exact fun e => hv ((Fintype.equivFin _).injective (Fin.ext e.symm))

omit [Fintype β] in
theorem read_top (τ : ι → β) (j : β) (x : β ⊕ ι → K) :
    (readBlock τ j x).coeff (dimB τ j) = x (.inl j) := by
  rw [readBlock,Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow,ite_eq_left rfl,
    lower,Polynomial.finsetSum_coeff,Finset.sum_eq_zero,add_zero]
  intro u _
  exact (Polynomial.coeff_C_mul_X_pow _ _ _).trans (ite_eq_right (Fin.isLt _).ne')

omit [Fintype β] in
theorem read_bound (τ : ι → β) (j : β) (x : β ⊕ ι → K) :
    (readBlock τ j x).natDegree ≤ dimB τ j := by
  rw [readBlock,lower]
  apply Polynomial.natDegree_add_le_of_degree_le
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le _)
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
    (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_X_pow_le _).trans (Fin.isLt _).le)

omit [Fintype β] in
theorem read_unique (τ : ι → β) (j : β) (x : β ⊕ ι → K)
    (S : Finset K) (hz : ∀ t ∈ S, Polynomial.eval t (readBlock τ j x) = 0)
    (h : dimB τ j < S.card ∨ dimB τ j ≤ S.card ∧ x (.inl j) = 0) :
    readBlock τ j x = 0 := by
  by_contra hp
  have b := Bi.many_roots _ hp (fun t : S => t.val) Subtype.val_injective
    (fun t => hz _ t.property)
  rw [Fintype.card_coe] at b
  have hb := read_bound τ j x
  rcases h with h | ⟨h,hx⟩
  · exact h.not_ge (b.trans hb)
  have hu := Polynomial.leadingCoeff_ne_zero.mpr hp
  rw [← Polynomial.coeff_natDegree,le_antisymm hb (h.trans b),read_top,hx] at hu
  exact hu rfl

def linear (τ : ι → β) (j : β) (t : K) : Poly τ K :=
  X (.inl j) * C (t ^ dimB τ j) +
    ∑ k : {u // τ u = j}, X (.inr k.val) * C (t ^ (Fintype.equivFin _ k).val)

omit [Fintype β] in
theorem linear_hom (τ : ι → β) (j : β) (t : K) (b : β) :
    (linear τ j t).IsWeightedHomogeneous (blockWeight (Sum.elim id τ) b)
      (if j = b then 1 else 0) := by
  have h (u : β ⊕ ι) (hu : Sum.elim id τ u = j) (c : K) :
      (X u * C c).IsWeightedHomogeneous (blockWeight (Sum.elim id τ) b)
        (if j = b then 1 else 0) := by
    rw [mul_comm, ← hu]
    exact (isWeightedHomogeneous_X K (blockWeight (Sum.elim id τ) b) u).C_mul c
  unfold linear
  apply IsWeightedHomogeneous.add
  · exact h (.inl j) rfl _
  apply IsWeightedHomogeneous.sum
  intro k _
  exact h (.inr k.val) k.property _

omit [Fintype β] in
theorem linear_eval (τ : ι → β) (j : β) (t : K) (x : β ⊕ ι → K) :
    eval x (linear τ j t) = Polynomial.eval t (readBlock τ j x) := by
  simp [linear,readBlock,lower,Polynomial.eval_finsetSum]

omit [Fintype β] in
theorem linear_dual (τ : ι → β) (j : β) (t : K) (μ : Module.Dual K (Poly τ K))
    (p : Poly τ K) :
    μ (p * linear τ j t) = Polynomial.eval t (readBlock τ j (fun u => μ (p * X u))) := by
  have hs (u : β ⊕ ι) (c : K) : μ (p * (X u * C c)) = μ (p * X u) * c := by
    rw [← mul_assoc,mul_comm _ (C c),← smul_eq_C_mul,map_smul,smul_eq_mul,mul_comm]
  simp only [linear,mul_add,mul_sum,map_add,map_sum,hs,readBlock,lower,Polynomial.eval_finsetSum,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]

end AlgebraicLifting.MultiResV8
