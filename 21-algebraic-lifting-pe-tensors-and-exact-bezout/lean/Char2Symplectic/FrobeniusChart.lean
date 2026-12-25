import Char2Symplectic.Transfer.Schur
import Char2Symplectic.Universal.Exact

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Frobenius
open Matrix MvPolynomial Universal.Frequency Transfer
variable {ι σ τ K : Type} [Field K] [Fintype ι] [DecidableEq ι] [Fintype τ]

def schur (U : Matrix ι ι (MvPolynomial σ K)) (b : σ → ι → MvPolynomial σ K)
    (j : σ) := X j * U.det - (U.cramer (b j)) ⬝ᵥ (b j)

theorem schurDegree (U : Matrix ι ι (MvPolynomial σ K)) (b : σ → ι → MvPolynomial σ K)
    {D : ℕ} (hd : 1 ≤ D) (hu : ∀ i j, (U i j).totalDegree ≤ D)
    (hb : ∀ j i, (b j i).totalDegree ≤ D) (j : σ) :
    (schur U b j).totalDegree ≤ (Fintype.card ι + 1) * D := by
  rw [add_mul, one_mul, schur]
  apply (totalDegree_sub _ _).trans
  apply max_le
  · apply (totalDegree_mul _ _).trans
    rw [totalDegree_X, add_comm]
    exact Nat.add_le_add (detTotal U hu) hd
  apply totalDegree_finsetSum_le
  intro i _
  apply (totalDegree_mul _ _).trans
  apply Nat.add_le_add _ (hb j i)
  rw [cramer_apply]
  apply detTotal
  intro a c
  rw [updateCol_apply]
  split
  · exact hb j a
  · exact hu a c

theorem cramerRelation (T : Matrix τ τ K) (e : ι → τ)
    (ht : T.transpose = T) (he : (T.submatrix e e).det ≠ 0)
    (hr : T.rank = Fintype.card ι) (j : τ) :
    let U := T.submatrix e e
    let b := fun i => T (e i) j
    T j j * U.det - U.cramer b ⬝ᵥ b = 0 := by
  classical
  intro U b
  let q := U.cramer b
  let z := (∑ i, q i • Pi.single (e i) (1 : K)) - U.det • Pi.single j 1
  have hz (k : τ) : (T *ᵥ z) k = (∑ i, T k (e i) * q i) - U.det * T k j := by
    simp only [z, mulVec_sub, mulVec_sum, mulVec_smul, mulVec_single_one, Pi.sub_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply]
    simp only [mul_comm]
  have h0 : T *ᵥ z = 0 := by
    apply Pencil.principalKernel T e he hr
    intro i
    rw [hz, sub_eq_zero]
    exact congrFun (U.mulVec_cramer b) i
  have hj := hz j
  rw [h0, Pi.zero_apply, eq_comm, sub_eq_zero] at hj
  have sym (i k : τ) : T i k = T k i := congrArg (fun M => M k i) ht
  have hdot : q ⬝ᵥ b = U.det * T j j := by
    rw [← hj]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]; exact congrArg (· * q i) (sym (e i) j)
  rw [sub_eq_zero,mul_comm]
  exact hdot.symm

omit [Fintype ι] [DecidableEq ι] in
theorem quiet {p : ℕ} [CharP K p] (g : ι → MvPolynomial σ K)
    (f : MvPolynomial ι K) (k : σ) :
    pderiv k (bind₁ g (bind₁ (fun i => (X i : MvPolynomial ι K)^p) f)) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C => simp
  | add _ _ ha hb => simp [ha,hb]
  | mul_X _ _ ih =>
    simp only [map_mul,bind₁_X_right,map_pow,pderiv_mul,ih,pderiv_pow,
      CharP.cast_eq_zero (MvPolynomial σ K) p,zero_mul,mul_zero,add_zero]

theorem quietDet (U : Matrix ι ι (MvPolynomial σ K)) (k : σ)
    (hu : ∀ i j, pderiv k (U i j) = 0) : pderiv k U.det = 0 := by
  rw [Matrix.det_apply',map_sum]
  apply Finset.sum_eq_zero
  intro π _
  rw [← map_intCast (MvPolynomial.C : K →+* MvPolynomial σ K),pderiv_C_mul]
  suffices h : ∀ s : Finset ι, pderiv k (∏ i ∈ s, U (π i) i) = 0 by rw [h,mul_zero]
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi,pderiv_mul,hu,ih,zero_mul,mul_zero,add_zero]

theorem schurSimple [Fintype σ] [DecidableEq σ] (U : Matrix ι ι (MvPolynomial σ K))
    (b : σ → ι → MvPolynomial σ K) (x : σ → K)
    (hu : ∀ k i j, pderiv k (U i j) = 0) (hb : ∀ k j i, pderiv k (b j i) = 0)
    (he : ((eval x).mapMatrix U).det ≠ 0) :
    (Matrix.of fun i j => eval x (pderiv j (schur U b i))).det ≠ 0 := by
  have hc (k i j) : pderiv k (U.cramer (b i) j) = 0 := by
    rw [cramer_apply]
    apply quietDet
    intro a c
    rw [updateCol_apply]
    split
    · exact hb _ _ _
    exact hu _ _ _
  have hh : (Matrix.of fun i j => eval x (pderiv j (schur U b i))) =
      ((eval x).mapMatrix U).det • (1 : Matrix σ σ K) := by
    ext i j
    simp only [of_apply,schur,dotProduct,map_sub,map_sum,pderiv_mul,hc,hb,
      quietDet U j (hu j),zero_mul,mul_zero,add_zero,Finset.sum_const_zero,sub_zero,
      map_mul,RingHom.map_det,Matrix.smul_apply,smul_eq_mul]
    by_cases h : i = j
    · subst j; simp
    simp [h]
  rw [hh,det_smul,det_one,mul_one]
  exact pow_ne_zero _ he

theorem evalSchur (U : Matrix ι ι (MvPolynomial σ K))
    (b : σ → ι → MvPolynomial σ K) (x : σ → K) (j : σ) :
    eval x (schur U b j) =
      x j * ((eval x).mapMatrix U).det -
        ((eval x).mapMatrix U).cramer (eval x ∘ b j) ⬝ᵥ (eval x ∘ b j) := by
  simp only [schur, dotProduct,map_sub,map_mul,map_sum,eval_X,RingHom.map_det,cramer_apply,
    Function.comp_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : (eval x).mapMatrix (U.updateCol i (b j)) =
      ((eval x).mapMatrix U).updateCol i (eval x ∘ b j) := by
    ext k l
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, updateCol_apply, Function.comp_apply]
    split <;> rfl
  rw [he]

end Char2Symplectic.Frobenius
