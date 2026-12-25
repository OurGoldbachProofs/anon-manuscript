import AlgebraicLifting.MixedVolume.BlockBounds
import AlgebraicLifting.OddTensor.Cramer
import AlgebraicLifting.Core.WeightedGrowth

/-! # Sparse and block bounds on the Cramer chart

The determinant-open locus is essential for the Jacobian argument.
No condition is imposed on the locus where the determinant vanishes. -/

noncomputable section
namespace AlgebraicLifting.MixedVolume
open AlgebraicLifting.OddTensor MvPolynomial Finset

variable {ι σ β S K : Type} [Field K] [Fintype ι] [DecidableEq ι]
  [Fintype σ] [DecidableEq σ] [Fintype S] {m p : ℕ} [CharP K p]

theorem chart_simple (hm : p ∣ m)
    (U : Matrix ι ι (MvPolynomial σ K)) (b : σ → ι → MvPolynomial σ K) (w : ι → K)
    (x : S → σ → K) (hi : Function.Injective x)
    (hz : ∀ s j, eval (x s) (equationsP m U b w j) = 0)
    (hn : ∀ s, ((eval (x s)).mapMatrix U).det ≠ 0) :
    Fintype.card S ≤ Nat.card (Core.SimpleZeros (equationsP m U b w)) := by
  let f := equationsP m U b w
  have hf := (Core.exactBezout f (fun i => (f i).totalDegree) (fun _ => le_rfl)).1
  let e : S → Core.SimpleZeros f := fun s => ⟨x s,hz s,by
    unfold f
    rw [jacobian m hm]
    exact pow_ne_zero _ (hn s)⟩
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective e (fun _ _ h => hi (congrArg Subtype.val h))

theorem chartNewton (hm : p ∣ m)
    (U : Matrix ι ι (MvPolynomial σ K)) (b : σ → ι → MvPolynomial σ K) (w : ι → K)
    (x : S → σ → K) (hi : Function.Injective x)
    (hz : ∀ s j, eval (x s) (equationsP m U b w j) = 0)
    (hn : ∀ s, ((eval (x s)).mapMatrix U).det ≠ 0) :
    (Fintype.card S : ℝ) ≤ mixedVolume (fun j => (affinePoly (equationsP m U b w j)).body) :=
  (Nat.cast_le.mpr (chart_simple hm U b w x hi hz hn)).trans (affineNewton _).2

variable [DecidableEq β] (τ : σ → β)

def cramerDegree (m : ℕ) (U : Matrix ι ι (MvPolynomial σ K))
    (b : σ → ι → MvPolynomial σ K) (j : σ) (k : β) : ℕ :=
  max (blockWeight τ k j + m * blockDegree τ k U.det)
    (univ.sup fun i => m * blockDegree τ k (U.cramer (b j) i))

omit [CharP K p] [Fintype S] [Fintype σ] [DecidableEq σ] in
theorem equations_blockDegree (m : ℕ) (U : Matrix ι ι (MvPolynomial σ K))
    (b : σ → ι → MvPolynomial σ K) (w : ι → K) (j : σ) (k : β) :
    blockDegree τ k (equationsP m U b w j) ≤ cramerDegree τ m U b j k := by
  classical
  let v := blockWeight τ k
  have hv : weightedTotalDegree v (X j : MvPolynomial σ K) ≤ v j := by
    apply Finset.sup_le
    intro e he
    rw [support_X,mem_singleton] at he
    simp [he,Finsupp.weight_single]
  apply Finset.sup_le
  intro e he
  unfold equationsP at he
  rcases mem_union.mp (support_add he) with h | h
  · exact le_max_of_le_left ((le_weightedTotalDegree _ h).trans
      (Core.Simplex.product_bound v _ _ hv (Core.Simplex.power_bound _ _ le_rfl m)))
  obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp (support_sum h)
  have hc : weightedTotalDegree v (C (w i) : MvPolynomial σ K) ≤ 0 := by
    apply Finset.sup_le
    intro l hl
    rw [← monomial_zero'] at hl
    have := mem_singleton.mp (support_monomial_subset hl)
    simp [this]
  apply le_max_of_le_right
  apply le_trans _ (le_sup (f := fun t => m * blockDegree τ k (U.cramer (b j) t)) hi)
  rw [← zero_add (m * _)]
  exact (le_weightedTotalDegree _ hi').trans
    (Core.Simplex.product_bound v _ _ hc (Core.Simplex.power_bound _ _ le_rfl m))

/-- Separate degree budgets for the pivot and replacement determinants. -/
theorem chartBlocks [Fintype β] (hm : p ∣ m)
    (U : Matrix ι ι (MvPolynomial σ K)) (b : σ → ι → MvPolynomial σ K) (w : ι → K)
    (x : S → σ → K) (hi : Function.Injective x)
    (hz : ∀ s j, eval (x s) (equationsP m U b w j) = 0)
    (hn : ∀ s, ((eval (x s)).mapMatrix U).det ≠ 0) :
    Fintype.card S ≤ multihomCoeff τ (cramerDegree τ m U b) :=
  (chart_simple hm U b w x hi hz hn).trans
    (multihomBezout τ _ _ (equations_blockDegree τ m U b w)).2

end AlgebraicLifting.MixedVolume
