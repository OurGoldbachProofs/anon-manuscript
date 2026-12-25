import AlgebraicLifting.MixedVolume.BlockChart

/-! # Simplicity in a common chart

The radial direction of each block annihilates all homogeneous rows by
Euler's identity. The normalizing rows pair with these directions as the
identity, so they complete a full rank rectangular Jacobian. -/

noncomputable section
namespace AlgebraicLifting.MixedVolume
open Finset MvPolynomial
open scoped Matrix
variable {ι β γ K L : Type} [Field K] [Field L] [Fintype ι] [Fintype γ]

/-- Independence over an extension field, using preimages of the
standard basis under the original matrix. -/
theorem extendRows [DecidableEq ι] (e : K →+* L) (J : Matrix ι γ K)
    (h : J.rank = Fintype.card ι) (w : ι → L)
    (hw : ∀ k, ∑ i, w i * e (J i k) = 0) (i : ι) : w i = 0 := by
  obtain ⟨v, hv⟩ := Matrix.mulVec_surjective_iff_rank_eq_card.mpr h (Pi.single i 1)
  have hmap : J.map e *ᵥ (e ∘ v) = Pi.single i 1 := by
    ext j
    have hj := congrArg e (congrFun hv j)
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply, apply_ite e] using hj
  have hz : w ᵥ* J.map e = 0 := funext fun k => hw k
  rw [← dotProduct_single_one w i, ← hmap, Matrix.dotProduct_mulVec, hz, zero_dotProduct]

variable [Fintype β] [DecidableEq β] [DecidableEq ι]

theorem chart_independence (t : (β ⊕ ι) → β) (d : ι → β → ℕ)
    (g : ι → MvPolynomial (β ⊕ ι) L) (hg : ∀ i, BlockHomogeneous t (d i) (g i))
    (a y : (β ⊕ ι) → L) (hy : ∀ i, eval y (g i) = 0) (ha : ∀ j, chartSum t a y j = 1)
    (hind : ∀ w : ι → L, (∀ k, ∑ i, w i * eval y (pderiv k (g i)) = 0) → ∀ i, w i = 0) :
    (Matrix.of fun i k => eval y (pderiv k
      (Sum.elim (fun j => blockForm t a j - 1) g i))).det ≠ 0 := by
  let M := Matrix.of fun i k => eval y (pderiv k (Sum.elim (fun j => blockForm t a j - 1) g i))
  intro h
  obtain ⟨w, hw, he⟩ : ∃ w ≠ 0, w ᵥ* M = 0 := Matrix.exists_vecMul_eq_zero_iff.mpr h
  have hz (j : β) : w (.inl j) = 0 := by
    let v := fun k => (blockWeight t j k : L) * y k
    have hv : M *ᵥ v = Pi.single (.inl j) 1 := by
      ext k
      cases k with
      | inl k =>
        simp only [Pi.single_apply, Sum.inl.injEq]
        exact chart_pairing t a y k j (ha j)
      | inr i =>
        rw [Pi.single_eq_of_ne (by simp)]
        exact (hg i).euler (hy i) j
    rw [← dotProduct_single_one w (.inl j), ← hv, Matrix.dotProduct_mulVec, he, zero_dotProduct]
  refine hw (funext fun i => ?_)
  cases i with
  | inl j => exact hz j
  | inr i =>
    apply hind (fun i => w (.inr i)) _ i
    intro k
    have hk := congrFun he k
    simpa only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, hz, zero_mul, sum_const_zero,
      zero_add, Pi.zero_apply, M, Matrix.of_apply, Sum.elim_inr] using hk

theorem rescaledRows [Infinite L] (e : K →+* L) (t : γ → β) (d : ι → β → ℕ)
    (f : ι → MvPolynomial γ K) (hf : ∀ i, BlockHomogeneous t (d i) (f i))
    (x : γ → K) (hj : (Matrix.of fun i k => eval x (pderiv k (f i))).rank = Fintype.card ι)
    (c : β → L) (hc : ∀ j, c j ≠ 0) (w : ι → L)
    (hw : ∀ k, ∑ i, w i * eval (rescale t c (e ∘ x))
      (pderiv k (MvPolynomial.map e (f i))) = 0) (i : ι) : w i = 0 := by
  let D (i) := ∏ j, c j ^ d i j
  have hd : D i ≠ 0 := prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hc j)
  refine (mul_eq_zero.mp (show w i * D i = 0 from ?_)).resolve_right hd
  refine extendRows e _ hj (fun i => w i * D i) ?_ i
  intro k
  refine Eq.trans ?_ (show (∑ i, w i * eval (rescale t c (e ∘ x))
    (pderiv k (MvPolynomial.map e (f i)))) * c (t k) = 0 by rw [hw, zero_mul])
  rw [sum_mul]
  refine sum_congr rfl fun r _ => ?_
  have he := ((hf r).map e).pderiv_rescale c (e ∘ x) k
  rw [pderiv_map, Core.mapPoint] at he
  rw [pderiv_map, mul_assoc, mul_assoc (w r), he]
  rfl

end AlgebraicLifting.MixedVolume
