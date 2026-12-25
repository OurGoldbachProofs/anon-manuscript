import AlgebraicLifting.MixedVolume.Slices

/-! # Row shifts on the torus

Multiplication by a monomial rescales the Jacobian at a common zero.
The support translation is exact even when a row polynomial vanishes.
-/

noncomputable section
namespace AlgebraicLifting.MixedVolume
open scoped Pointwise
open MvPolynomial

variable {ι K : Type} [Field K] [Fintype ι] [DecidableEq ι]

/-- The determinant formula applies to arbitrary row multipliers. -/
theorem jacobian_rescale (g f : ι → MvPolynomial ι K) (x : ι → K)
    (hz : ∀ i, eval x (f i) = 0) :
    (Matrix.of fun i j => eval x (pderiv j (g i * f i))).det =
      (∏ i, eval x (g i)) * (Matrix.of fun i j => eval x (pderiv j (f i))).det := by
  have he : (Matrix.of fun i j => eval x (pderiv j (g i * f i))) =
      Matrix.diagonal (fun i => eval x (g i)) *
        Matrix.of (fun i j => eval x (pderiv j (f i))) := by
    ext i j
    simp only [Matrix.diagonal_mul, Matrix.of_apply, pderiv_mul, map_add, map_mul,
      hz, mul_zero, zero_add]
  rw [he, Matrix.det_mul, Matrix.det_diagonal]

omit [Fintype ι] [DecidableEq ι] in
theorem eval_term_ne (e : ι →₀ ℕ) (x : ι → K) (ht : ∀ j, x j ≠ 0) :
    eval x (Core.term e) ≠ 0 := by
  rw [Core.term, eval_monomial, one_mul, Finsupp.prod]
  exact Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (ht j)

theorem simple_monomial_iff (a : ι → ι →₀ ℕ) (f : ι → MvPolynomial ι K)
    (x : ι → K) (ht : ∀ j, x j ≠ 0) :
    ((∀ i, eval x (Core.term (a i) * f i) = 0) ∧
      (Matrix.of fun i j => eval x (pderiv j (Core.term (a i) * f i))).det ≠ 0) ↔
    ((∀ i, eval x (f i) = 0) ∧
      (Matrix.of fun i j => eval x (pderiv j (f i))).det ≠ 0) := by
  have he (i) : eval x (Core.term (a i) * f i) = 0 ↔ eval x (f i) = 0 := by
    rw [map_mul, mul_eq_zero, or_iff_right (eval_term_ne _ x ht)]
  simp_rw [he]
  apply and_congr_right
  intro hz
  rw [jacobian_rescale (fun i => Core.term (a i)) f x hz, mul_ne_zero_iff,
    and_iff_right (Finset.prod_ne_zero_iff.mpr fun i _ => eval_term_ne _ x ht)]

omit [DecidableEq ι]

theorem hull_shift (V : Finset (ι → ℕ)) (a : ι → ℕ) :
    hull (V.image (a + ·)) = {embed a} + hull V := by
  rw [hull, hull, ← convexHull_singleton (𝕜 := ℝ) (embed a), ← convexHull_add,
    Set.singleton_add, Finset.coe_image, Set.image_image, Set.image_image]
  simp only [embed_add]

theorem hull_monomial_mul (a : ι →₀ ℕ) (p : MvPolynomial ι K) :
    hull ((Core.term a * p).support.image Finsupp.equivFunOnFinite) =
      {embed a} + hull (p.support.image Finsupp.equivFunOnFinite) := by
  rw [← hull_shift, Finset.image_image]
  congr 1
  ext x
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨e, he, rfl⟩
    rw [mem_support_iff, Core.term, coeff_monomial_mul'] at he
    split at he
    · rename_i h
      refine ⟨e - a, mem_support_iff.mpr (by simpa using he), ?_⟩
      exact congrArg Finsupp.equivFunOnFinite (add_tsub_cancel_of_le h)
    exact (he rfl).elim
  · rintro ⟨e, he, rfl⟩
    refine ⟨a + e, mem_support_iff.mpr ?_, rfl⟩
    rw [Core.term, coeff_monomial_mul', ite_eq_left le_self_add, one_mul,
      add_tsub_cancel_left]
    exact mem_support_iff.mp he

theorem mixedVolume_monomial_mul (a : ι → ι →₀ ℕ) (f : ι → MvPolynomial ι K) :
    mixedVolume (fun i => hull ((Core.term (a i) * f i).support.image Finsupp.equivFunOnFinite)) =
      mixedVolume (fun i => hull ((f i).support.image Finsupp.equivFunOnFinite)) := by
  simp_rw [hull_monomial_mul]
  exact mixedVolume_translate _ _

end AlgebraicLifting.MixedVolume
