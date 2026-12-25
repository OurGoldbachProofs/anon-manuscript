import AlgebraicLifting.Core.Selection

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.OddTensor
open Matrix MvPolynomial

variable {ι σ K : Type} [Field K] [Fintype ι] [DecidableEq ι]

variable {D : ℕ}

theorem detDegree (U : Matrix ι ι (MvPolynomial σ K))
    (hu : ∀ i j, (U i j).totalDegree ≤ D) : U.det.totalDegree ≤ Fintype.card ι * D := by
  rw [Matrix.det_apply']
  apply totalDegree_finsetSum_le
  intro π _
  apply (totalDegree_mul _ _).trans
  rw [← map_intCast (MvPolynomial.C : K →+* MvPolynomial σ K), totalDegree_C, zero_add]
  apply (totalDegree_finsetProd _ _).trans
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hu (π i) i)

/- The Cramer numerators of a null vector appear only through powers. -/
variable (m : ℕ)

def equationsP (U : Matrix ι ι (MvPolynomial σ K)) (b : σ → ι → MvPolynomial σ K)
    (w : ι → K) (j : σ) : MvPolynomial σ K :=
  X j * U.det ^ m + ∑ i, C (w i) * (U.cramer (b j) i) ^ m

theorem equationsDegree (U : Matrix ι ι (MvPolynomial σ K)) (b : σ → ι → MvPolynomial σ K)
    (w : ι → K) (hu : ∀ i j, (U i j).totalDegree ≤ D)
    (hb : ∀ j i, (b j i).totalDegree ≤ D) (j : σ) :
    (equationsP m U b w j).totalDegree ≤ 1 + m * (Fintype.card ι * D) := by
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

theorem evalEquations (U : Matrix ι ι (MvPolynomial σ K)) (b : σ → ι → MvPolynomial σ K)
    (w : ι → K) (x : σ → K) (j : σ) :
    eval x (equationsP m U b w j) =
      x j * ((eval x).mapMatrix U).det ^ m +
      ∑ i, w i * (((eval x).mapMatrix U).cramer (eval x ∘ b j) i) ^ m := by
  simp only [equationsP, map_add, map_mul, map_pow, map_sum, eval_C, eval_X, cramer_apply,
    RingHom.map_det]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : (eval x).mapMatrix (U.updateCol i (b j)) =
      ((eval x).mapMatrix U).updateCol i (eval x ∘ b j) := by
    ext k l
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, updateCol_apply, Function.comp_apply]
    split <;> rfl
  rw [he]

variable {p : ℕ} [CharP K p] [Fintype σ] [DecidableEq σ]

theorem jacobian (hm : p ∣ m) (U : Matrix ι ι (MvPolynomial σ K))
    (b : σ → ι → MvPolynomial σ K) (w : ι → K) (x : σ → K) :
    (Matrix.of fun i j => eval x (pderiv j (equationsP m U b w i))).det =
      ((eval x).mapMatrix U).det ^ (m * Fintype.card σ) := by
  have hc := (CharP.cast_eq_zero_iff (MvPolynomial σ K) p m).mpr hm
  have he : (Matrix.of fun i j => eval x (pderiv j (equationsP m U b w i))) =
      Matrix.diagonal (fun _ : σ => ((eval x).mapMatrix U).det ^ m) := by
    ext i j
    simp [equationsP, hc, pderiv_X, Pi.single_apply,
      diagonal_apply, apply_ite (eval x), RingHom.map_det]
  rw [he, Matrix.det_diagonal, pow_mul]
  simp

theorem chartBound {S : Type} [Fintype S] (hm : p ∣ m)
    (U : Matrix ι ι (MvPolynomial σ K)) (b : σ → ι → MvPolynomial σ K)
    (w : ι → K) (hu : ∀ i j, (U i j).totalDegree ≤ D)
    (hb : ∀ j i, (b j i).totalDegree ≤ D) (x : S → σ → K) (hi : Function.Injective x)
    (hz : ∀ s j, eval (x s) (equationsP m U b w j) = 0)
    (hn : ∀ s, ((eval (x s)).mapMatrix U).det ≠ 0) :
    Fintype.card S ≤ (1 + m * (Fintype.card ι * D)) ^ Fintype.card σ := by
  refine AlgebraicLifting.Core.exactFamilyBound _ _ (equationsDegree m U b w hu hb) x hi hz ?_
  intro s
  rw [jacobian m hm]
  exact pow_ne_zero _ (hn s)

end AlgebraicLifting.OddTensor
