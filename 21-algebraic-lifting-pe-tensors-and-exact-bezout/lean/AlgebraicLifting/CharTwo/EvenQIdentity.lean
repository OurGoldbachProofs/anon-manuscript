import AlgebraicLifting.CharTwo.EvenQDeterminant

/-! # The characteristic-two rank-one correction

The identity is valid over a commutative ring of characteristic two, with
an arbitrary correction polynomial. The finite-field transfer uses X^q + X.
-/

noncomputable section

namespace AlgebraicLifting.CharTwo.Transfer.EvenQ

open Matrix Polynomial Finset

variable {ι R : Type} [CommRing R]

theorem linear_symmetric {A B : Matrix ι ι R} (ha : Aᵀ = A) (hb : Bᵀ = B) :
    (linear A B)ᵀ = linear A B := by
  simp only [linear, transpose_add, transpose_smul, ← transpose_map, ha, hb]

variable [DecidableEq ι] [CharP R 2]

theorem diagonal_sum (f : ι → ι → R) (hf : ∀ i j, f i j = f j i) (s : Finset ι) :
    ∑ i ∈ s, ∑ j ∈ s, f i j = ∑ i ∈ s, f i i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have e : ∑ i ∈ s, f i a = ∑ i ∈ s, f a i := sum_congr rfl fun i _ => hf i a
    simp only [sum_insert ha, sum_add_distrib, ih, e]
    rw [add_assoc, ← add_assoc (∑ i ∈ s, f a i), CharTwo.add_self_eq_zero, zero_add]

variable [Fintype ι]

theorem contract_diagonal (M B : Matrix ι ι R) (hM : Mᵀ = M) (hB : Bᵀ = B) :
    ∑ i, ∑ j, M.adjugate j i * B i j = ∑ i, M.adjugate i i * B i i := by
  refine diagonal_sum _ ?_ univ
  intro i j
  have hs : M.adjugateᵀ = M.adjugate := by rw [adjugate_transpose, hM]
  rw [show M.adjugate j i = M.adjugate i j from congrArg (fun T => T i j) hs,
    show B i j = B j i from congrArg (fun T => T j i) hB]

theorem formal_identity (A B : Matrix ι ι R) (ha : Aᵀ = A) (hb : Bᵀ = B)
    (d : ι → R) (hd : ∀ i, d i ^ 2 = B i i) (t : R[X]) :
    (linear A B + t • vecMulVec (C ∘ d) (C ∘ d)).det =
      (linear A B).det + t * derivative (linear A B).det := by
  let M := linear A B
  have hm := linear_symmetric ha hb
  have he (i j : ι) : derivative (M i j) = C (B i j) := by simp [M, linear]
  have hs : (B.map C)ᵀ = B.map C := by rw [← transpose_map, hb]
  have hv : (vecMulVec (C ∘ d) (C ∘ d))ᵀ = vecMulVec (C ∘ d) (C ∘ d) := by
    ext i j
    simp [vecMulVec_apply, mul_comm]
  rw [det_rank_one, derivative_det]
  apply congrArg (fun z => M.det + t * z)
  let V := vecMulVec (C ∘ d) (C ∘ d)
  change (∑ i, ∑ j, M.adjugate j i * V i j) = ∑ i, ∑ j, M.adjugate j i * derivative (M i j)
  simp_rw [he]
  change (∑ i, ∑ j, M.adjugate j i * V i j) = ∑ i, ∑ j, M.adjugate j i * B.map C i j
  rw [contract_diagonal M V hm hv, contract_diagonal M (B.map C) hm hs]
  exact sum_congr rfl fun i _ => by rw [show V i i = B.map C i i from by
    change C (d i) * C (d i) = C (B i i)
    rw [← map_mul, ← pow_two, hd]]

theorem evenQIdentity (A B : Matrix ι ι R) (ha : Aᵀ = A) (hb : Bᵀ = B)
    (d : ι → R) (hd : ∀ i, d i ^ 2 = B i i) (q : ℕ) :
    (linear A B + (X ^ q + X : R[X]) • vecMulVec (C ∘ d) (C ∘ d)).det =
      (linear A B).det + (X ^ q + X) * derivative (linear A B).det :=
  formal_identity A B ha hb d hd _

end AlgebraicLifting.CharTwo.Transfer.EvenQ
