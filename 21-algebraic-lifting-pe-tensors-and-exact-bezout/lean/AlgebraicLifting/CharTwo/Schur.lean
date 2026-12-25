import AlgebraicLifting.CharTwo.PointCountProof
import AlgebraicLifting.CharTwo.Principal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.CharTwo.Transfer
open Matrix MvPolynomial AlgebraicLifting.CharTwo.Frequency
variable {ι σ K : Type} [Field K]

theorem substDegree (g : ι → MvPolynomial σ K) (hg : ∀ i, (g i).totalDegree ≤ 1)
    (p : MvPolynomial ι K) : (bind₁ g p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro e he
  refine le_trans ?_ (le_totalDegree he)
  rw [monomial_eq, map_mul, bind₁_C_right, Finsupp.prod, map_prod]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  apply (totalDegree_finsetProd _ _).trans
  change _ ≤ ∑ i ∈ e.support, e i
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_pow, bind₁_X_right]
  simpa using (totalDegree_pow (g i) (e i)).trans (Nat.mul_le_mul_left _ (hg i))

variable [Fintype ι] [DecidableEq ι]

theorem detTotal (U : Matrix ι ι (MvPolynomial σ K)) {D : ℕ}
    (hu : ∀ i j, (U i j).totalDegree ≤ D) :
    U.det.totalDegree ≤ Fintype.card ι * D := by
  rw [Matrix.det_apply']
  apply totalDegree_finsetSum_le
  intro π _
  apply (totalDegree_mul _ _).trans
  rw [← map_intCast (MvPolynomial.C : K →+* MvPolynomial σ K), totalDegree_C, zero_add]
  apply (totalDegree_finsetProd _ _).trans
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hu (π i) i)

def schur (U : Matrix ι ι (MvPolynomial σ K)) (b : σ → ι → MvPolynomial σ K)
    (j : σ) := X j * U.det + (U.cramer (b j)) ⬝ᵥ (b j)

theorem schurDegree (U : Matrix ι ι (MvPolynomial σ K)) (b : σ → ι → MvPolynomial σ K)
    {D : ℕ} (hd : 1 ≤ D) (hu : ∀ i j, (U i j).totalDegree ≤ D)
    (hb : ∀ j i, (b j i).totalDegree ≤ D) (j : σ) :
    (schur U b j).totalDegree ≤ (Fintype.card ι + 1) * D := by
  rw [add_mul, one_mul, schur]
  apply (totalDegree_add _ _).trans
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

variable [CharP K 2]

theorem identitySchur (U : Matrix ι ι (MvPolynomial σ K)) (b : σ → ι → MvPolynomial σ K)
    (w : ι → K) (hs : Uᵀ = U) (hw : ∀ i, U i i = C (w i)) (j : σ) :
    schur U b j * U.det = Chart.equations U b w j := by
  let q := U.cramer (b j)
  have h : q ⬝ᵥ U *ᵥ q = ∑ i, C (w i) * q i ^ 2 := by
    let L := FractionRing (MvPolynomial σ K)
    let g := algebraMap (MvPolynomial σ K) L
    apply IsFractionRing.injective (MvPolynomial σ K) L
    change g _ = g _
    have hsy (i k : ι) : (g.mapMatrix U) i k = (g.mapMatrix U) k i :=
      congrArg g (congrArg (fun M => M k i) hs)
    have hh := Chart.quadratic (g.mapMatrix U) hsy (g ∘ q)
    simp only [dotProduct, mulVec, RingHom.mapMatrix_apply, Matrix.map_apply,
      Function.comp_apply, hw] at hh
    simp only [dotProduct, mulVec, map_sum, map_mul, map_pow]
    exact hh
  rw [show U *ᵥ q = U.det • b j from U.mulVec_cramer _, dotProduct_smul,
    smul_eq_mul, mul_comm] at h
  rw [schur, add_mul, mul_assoc, ← sq, Chart.equations, h]

variable [Fintype σ] [DecidableEq σ]

theorem schurSimple (U : Matrix ι ι (MvPolynomial σ K)) (b : σ → ι → MvPolynomial σ K)
    (w : ι → K) (hs : Uᵀ = U) (hw : ∀ i, U i i = C (w i)) (x : σ → K)
    (he : ((eval x).mapMatrix U).det ≠ 0)
    (hz : ∀ j, eval x (Chart.equations U b w j) = 0) :
    (∀ j, eval x (schur U b j) = 0) ∧
    (Matrix.of fun i j => eval x (pderiv j (schur U b i))).det ≠ 0 := by
  have h : ∀ j, eval x (schur U b j) = 0 := by
    intro j
    have hh := hz j
    rw [← identitySchur U b w hs hw, map_mul, RingHom.map_det] at hh
    exact (mul_eq_zero.mp hh).resolve_right he
  refine ⟨h, ?_⟩
  have hm : (Matrix.of fun i j => eval x (pderiv j (Chart.equations U b w i))) =
      ((eval x).mapMatrix U).det • (Matrix.of fun i j => eval x (pderiv j (schur U b i))) := by
    ext i j
    rw [of_apply, ← identitySchur U b w hs hw, pderiv_mul, map_add, map_mul, map_mul,
      h, RingHom.map_det, Matrix.smul_apply, of_apply, smul_eq_mul]
    ring
  have hj := Chart.jacobian U b w x he
  rw [hm, Matrix.det_smul] at hj
  exact right_ne_zero_of_mul hj

end AlgebraicLifting.CharTwo.Transfer
