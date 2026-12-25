import AlgebraicLifting.MixedVolume.VolumeTorusRows

/-! # Clearing Laurent exponents

An integer support is translated into the nonnegative orthant by its
coordinate minima. A Laurent row is a finitely supported coefficient
family on the integer lattice. We use logarithmic derivatives, so the
chain rule at a zero contains only two invertible diagonal factors.
-/

noncomputable section
namespace AlgebraicLifting.MixedVolume
open AlgebraicLifting.Core MvPolynomial Finset
open scoped Pointwise
variable {ι K : Type} [Field K]

def embedZ (v : ι → ℤ) : ι → ℝ := fun j => (v j : ℝ)

structure SignedPoly (ι : Type) where
  verts : Finset (ι → ℤ)
  ne : verts.Nonempty

namespace SignedPoly

variable (P : SignedPoly ι)

def body := convexHull ℝ (embedZ '' (P.verts : Set (ι → ℤ)))

def offset (j : ι) : ℕ := P.verts.sup fun v => (-v j).toNat

def clear (v : ι → ℤ) (j : ι) : ℕ := (P.offset j + v j : ℤ).toNat

theorem clear_cast (v : ι → ℤ) (hv : embedZ v ∈ P.body) (j : ι) :
    (P.clear v j : ℤ) = P.offset j + v j := by
  have hsub : P.body ⊆ Set.Ici (-(embed P.offset)) := by
    apply convexHull_min _ (convex_Ici _)
    rintro _ ⟨w,hw,rfl⟩
    intro i
    have h : (-w i).toNat ≤ P.offset i :=
      le_sup (f := fun v : ι → ℤ => (-v i).toNat) hw
    change -((P.offset i : ℕ) : ℝ) ≤ (w i : ℝ)
    exact_mod_cast (show -(P.offset i : ℤ) ≤ w i by omega)
  have hu : -((P.offset j : ℕ) : ℝ) ≤ (v j : ℝ) := hsub hv j
  have hi : -(P.offset j : ℤ) ≤ v j := by exact_mod_cast hu
  exact Int.toNat_of_nonneg (by omega)

theorem clear_embed (v : ι → ℤ) (hv : embedZ v ∈ P.body) :
    embed (P.clear v) = embed P.offset + embedZ v := by
  funext i
  change (P.clear v i : ℝ) = (P.offset i : ℝ) + (v i : ℝ)
  rw [← Int.cast_natCast, P.clear_cast _ hv i, Int.cast_add, Int.cast_natCast]

variable [Fintype ι]

def cleared : Poly ι := ⟨P.verts.image P.clear, P.ne.image _⟩

theorem cleared_body : P.cleared.body = {embed P.offset} + P.body := by
  rw [Poly.body, cleared, hull, Finset.coe_image, Set.image_image, body,
    ← convexHull_singleton (𝕜 := ℝ) (embed P.offset), ← convexHull_add, Set.singleton_add,
    Set.image_image]
  congr 1
  apply Set.image_congr
  exact fun v hv => P.clear_embed v (subset_convexHull ℝ _ (Set.mem_image_of_mem _ hv))

theorem clear_mem (v : ι → ℤ) (hv : embedZ v ∈ P.body) :
    embed (P.clear v) ∈ P.cleared.body := by
  rw [P.clear_embed v hv, P.cleared_body]
  exact Set.add_mem_add rfl hv

end SignedPoly

variable [Fintype ι]

theorem mixedVolume_clear (P : ι → SignedPoly ι) :
    mixedVolume (fun i => (P i).cleared.body) = mixedVolume (fun i => (P i).body) := by
  simp_rw [SignedPoly.cleared_body]
  exact mixedVolume_translate _ _

def characterZ (v : ι → ℤ) (x : ι → Kˣ) : K := ∏ j, (x j : K) ^ v j

theorem character_clear (P : SignedPoly ι) (v : ι → ℤ) (hv : embedZ v ∈ P.body) (x : ι → Kˣ) :
    characterValue (P.clear v) x = characterValue P.offset x * characterZ v x := by
  rw [characterValue, characterValue, characterZ, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [← zpow_natCast, P.clear_cast _ hv j, zpow_add₀ (x j).ne_zero, zpow_natCast]

abbrev LaurentRow (ι K : Type) [Field K] := (ι → ℤ) →₀ K

namespace LaurentRow

variable (p : LaurentRow ι K)

def value (x : ι → Kˣ) : K := ∑ e : p.support, p e.val * characterZ e.val x

def logDerivative (x : ι → Kˣ) (j : ι) : K :=
  ∑ e : p.support, p e.val * characterZ e.val x * (e.val j : K)

def cleared (P : SignedPoly ι) : MvPolynomial ι K :=
  sparseRow (fun e : p.support => Finsupp.equivFunOnFinite.symm (P.clear e.val))
    (fun e => p e.val)

variable (P : SignedPoly ι)

theorem cleared_mem (hs : ∀ v ∈ p.support, embedZ v ∈ P.body) :
    p.cleared P ∈ slice K P.cleared.body := by
  apply sparseRow_mem
  intro v _
  exact P.clear_mem _ (hs _ v.property)

theorem eval_cleared (hs : ∀ v ∈ p.support, embedZ v ∈ P.body) (x : ι → Kˣ) :
    eval (fun k => (x k : K)) (p.cleared P) = characterValue P.offset x * p.value x := by
  rw [cleared, eval_sparseRow, value, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  change p e.val * characterValue (P.clear e.val) x = _
  rw [character_clear P _ (hs _ e.property)]
  ring

theorem log_cleared (hs : ∀ v ∈ p.support, embedZ v ∈ P.body) (x : ι → Kˣ) (j : ι) :
    eval (fun k => (x k : K)) (pderiv j (p.cleared P)) * (x j : K) =
      characterValue P.offset x * (p.logDerivative x j + p.value x * (P.offset j : K)) := by
  rw [cleared, log_sparseRow, logDerivative, value, sum_mul, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  change p e.val * characterValue (P.clear e.val) x * (P.clear e.val j : K) = _
  rw [character_clear P _ (hs _ e.property), ← Int.cast_natCast, P.clear_cast _ (hs _ e.property),
    Int.cast_add, Int.cast_natCast]
  ring

end LaurentRow

variable [DecidableEq ι]

def LaurentSimpleZeros (f : ι → LaurentRow ι K) :=
  {x : ι → Kˣ // (∀ i, (f i).value x = 0) ∧
    (Matrix.of fun i j => (f i).logDerivative x j).det ≠ 0}

/-- At a common zero, the row and column scalings are both invertible. -/
theorem laurent_simple_iff (P : ι → SignedPoly ι) (f : ι → LaurentRow ι K)
    (hs : ∀ i v, v ∈ (f i).support → embedZ v ∈ (P i).body) (x : ι → Kˣ) :
    ((∀ i, eval (fun j => (x j : K)) ((f i).cleared (P i)) = 0) ∧
      (Matrix.of fun i j => eval (fun k => (x k : K))
        (pderiv j ((f i).cleared (P i)))).det ≠ 0) ↔
    ((∀ i, (f i).value x = 0) ∧ (Matrix.of fun i j => (f i).logDerivative x j).det ≠ 0) := by
  have hz (i) : eval (fun j => (x j : K)) ((f i).cleared (P i)) = 0 ↔ (f i).value x = 0 := by
    rw [LaurentRow.eval_cleared _ _ (hs i), mul_eq_zero, or_iff_right (character_ne _ _)]
  simp_rw [hz]
  apply and_congr_right
  intro h
  let J := Matrix.of fun i j =>
    eval (fun k => (x k : K)) (pderiv j ((f i).cleared (P i)))
  let L := Matrix.of fun i j => (f i).logDerivative x j
  let y := fun i => (x i : K)
  let d := fun i => characterValue (P i).offset x
  have he : J * Matrix.diagonal y = Matrix.diagonal d * L := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [J, L, Matrix.of_apply, y, d, LaurentRow.log_cleared _ _ (hs i),
      h, zero_mul, add_zero]
  have hdet := congrArg Matrix.det he
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal] at hdet
  change J.det ≠ 0 ↔ L.det ≠ 0
  have hy : ∏ i, y i ≠ 0 := prod_ne_zero_iff.mpr fun i _ => (x i).ne_zero
  have hd : ∏ i, d i ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => character_ne _ _
  rw [← and_iff_left hy (a := J.det ≠ 0), ← mul_ne_zero_iff, hdet, mul_ne_zero_iff,
    and_iff_right hd]

end AlgebraicLifting.MixedVolume
