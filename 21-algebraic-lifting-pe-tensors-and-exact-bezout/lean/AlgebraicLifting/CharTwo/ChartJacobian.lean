import AlgebraicLifting.CharTwo.Diagonal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.CharTwo.Frequency

namespace Chart
open Matrix MvPolynomial

variable {ι σ K : Type} [Field K] [Fintype ι] [DecidableEq ι]

/-- Off-diagonal terms of a symmetric form cancel in pairs. -/
theorem quadratic [CharP K 2] (T : Matrix ι ι K) (hT : ∀ i j, T i j = T j i) (q : ι → K) :
    q ⬝ᵥ T *ᵥ q = ∑ i, T i i * q i ^ 2 := by
  let g : ι × ι → K := fun p => if p.1 = p.2 then 0 else q p.1 * (T p.1 p.2 * q p.2)
  have hg : ∑ p, g p = 0 := by
    refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · rintro ⟨i,j⟩ _
      have h : g (i,j).swap = g (i,j) := by
        simp only [g, Prod.swap, hT j i, eq_comm (a := j) (b := i)]
        split <;> ring
      rw [h, CharTwo.add_self_eq_zero]
    · rintro ⟨i,j⟩ _ hn h
      have hij : j = i := congrArg Prod.fst h
      exact hn (by simp [g, hij])
    · intros
      exact Finset.mem_univ _
    · intros
      rfl
  rw [Fintype.sum_prod_type] at hg
  rw [← add_zero (∑ i, _), ← hg, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change q i * (∑ j, T i j * q j) = _
  rw [Finset.mul_sum]
  have hs : T i i * q i ^ 2 = ∑ j : ι, if i = j then T i i * q i ^ 2 else 0 := by simp
  rw [hs]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [g]
  split
  · subst j
    ring
  · ring

theorem detDegree (U : Matrix ι ι (MvPolynomial σ K))
    (hu : ∀ i j, (U i j).totalDegree ≤ 1) : U.det.totalDegree ≤ Fintype.card ι := by
  rw [Matrix.det_apply']
  apply totalDegree_finsetSum_le
  intro π _
  apply (totalDegree_mul _ _).trans
  rw [← map_intCast (MvPolynomial.C : K →+* MvPolynomial σ K), totalDegree_C, zero_add]
  apply (totalDegree_finsetProd _ _).trans
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hu (π i) i)

/-- The Cramer numerators of a null vector appear only through squares. -/
def equations (U : Matrix ι ι (MvPolynomial σ K)) (b : σ → ι → MvPolynomial σ K)
    (w : ι → K) (j : σ) : MvPolynomial σ K :=
  X j * U.det ^ 2 + ∑ i, C (w i) * (U.cramer (b j) i) ^ 2

theorem equationsDegree (U : Matrix ι ι (MvPolynomial σ K)) (b : σ → ι → MvPolynomial σ K)
    (w : ι → K) (hu : ∀ i j, (U i j).totalDegree ≤ 1)
    (hb : ∀ j i, (b j i).totalDegree ≤ 1) (j : σ) :
    (equations U b w j).totalDegree ≤ 1 + 2 * Fintype.card ι := by
  apply (totalDegree_add _ _).trans
  apply max_le
  · apply (totalDegree_mul _ _).trans
    rw [totalDegree_X]
    exact Nat.add_le_add_left ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (detDegree U hu))) _
  apply totalDegree_finsetSum_le
  intro i _
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, cramer_apply]
  apply Nat.add_le_add (by decide : 0 ≤ 1)
  apply (totalDegree_pow _ _).trans
  apply Nat.mul_le_mul_left
  apply detDegree
  intro a c
  rw [updateCol_apply]
  split
  · exact hb j a
  · exact hu a c

/-- Multiplication by the constant adjugate preserves the linear degree budget. -/
theorem numeratorDegree (U : Matrix ι ι K) (b : ι → MvPolynomial σ K)
    (hb : ∀ i, (b i).totalDegree ≤ 1) (i : ι) :
    (((C : K →+* MvPolynomial σ K).mapMatrix U).cramer b i).totalDegree ≤ 1 := by
  rw [cramer_eq_adjugate_mulVec, ← RingHom.map_adjugate, mulVec, dotProduct]
  apply totalDegree_finsetSum_le
  intro j _
  apply (totalDegree_mul _ _).trans
  simpa using hb j

theorem constantDegree (U : Matrix ι ι K) (b : σ → ι → MvPolynomial σ K)
    (w : ι → K) (hb : ∀ j i, (b j i).totalDegree ≤ 1) (j : σ) :
    (equations ((C : K →+* MvPolynomial σ K).mapMatrix U) b w j).totalDegree ≤ 2 := by
  apply (totalDegree_add _ _).trans
  apply max_le
  · apply (totalDegree_mul _ _).trans
    rw [← RingHom.map_det, ← map_pow, totalDegree_X, totalDegree_C]
    decide
  apply totalDegree_finsetSum_le
  intro i _
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  exact (totalDegree_pow _ _).trans (by simpa using numeratorDegree U (b j) (hb j) i)

theorem evalEquations (U : Matrix ι ι (MvPolynomial σ K)) (b : σ → ι → MvPolynomial σ K)
    (w : ι → K) (x : σ → K) (j : σ) :
    eval x (equations U b w j) =
      x j * ((eval x).mapMatrix U).det ^ 2 +
      ∑ i, w i * (((eval x).mapMatrix U).cramer (eval x ∘ b j) i) ^ 2 := by
  simp only [equations, map_add, map_mul, map_pow, map_sum, eval_C, eval_X, cramer_apply,
    RingHom.map_det]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : (eval x).mapMatrix (U.updateCol i (b j)) =
      ((eval x).mapMatrix U).updateCol i (eval x ∘ b j) := by
    ext k l
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, updateCol_apply, Function.comp_apply]
    split <;> rfl
  rw [he]

theorem jacobian [Fintype σ] [DecidableEq σ] [CharP K 2]
    (U : Matrix ι ι (MvPolynomial σ K)) (b : σ → ι → MvPolynomial σ K)
    (w : ι → K) (x : σ → K) (hx : ((eval x).mapMatrix U).det ≠ 0) :
    (Matrix.of fun i j => eval x (pderiv j (equations U b w i))).det ≠ 0 := by
  have he : (Matrix.of fun i j => eval x (pderiv j (equations U b w i))) =
      Matrix.diagonal (fun _ : σ => ((eval x).mapMatrix U).det ^ 2) := by
    ext i j
    simp [equations, CharTwo.two_eq_zero, pderiv_X,
      Pi.single_apply, diagonal_apply, apply_ite (eval x), RingHom.map_det]
  rw [he, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ hx

end Chart
end AlgebraicLifting.CharTwo.Frequency
