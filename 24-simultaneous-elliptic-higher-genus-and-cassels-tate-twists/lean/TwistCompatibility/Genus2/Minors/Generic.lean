import TwistCompatibility.Genus2.Minors.Coefficients

noncomputable section
namespace TwistCompatibility.Genus2.Minors
open Matrix Transfer
variable {ι κ K L : Type} [Field K] [Field L] {r : κ → ℕ}

variable [Fintype ι]

def nullity (A : Matrix ι ι K) := Module.finrank K (LinearMap.ker A.mulVecLin)

theorem rank_nullity (A : Matrix ι ι K) : A.rank + nullity A = Fintype.card ι := by
  simpa only [Module.finrank_pi, rank, nullity] using LinearMap.finrank_range_add_finrank_ker A.mulVecLin

variable [Fintype κ]

def universal (A : Matrix ι ι K) (P : ∀ i, Matrix (Fin (r i)) ι K) :=
  (symbolic A P).map (algebraMap (MvPolynomial κ K) (FractionRing (MvPolynomial κ K)))

omit [Fintype ι] in
theorem universal_symm (A : Matrix ι ι K) (ha : Aᵀ = A)
    (P : ∀ i, Matrix (Fin (r i)) ι K) : (universal A P)ᵀ = universal A P := by
  rw [universal, ← transpose_map, symbolic, affine_symm _ (by rw [← transpose_map, ha])]

variable [DecidableEq ι] [DecidableEq κ] [CharP K 2]

theorem universal_det (hr : ∀ i, r i = 1 ∨ r i = 2)
    (A : Matrix ι ι K) (ha : Aᵀ = A) (P : ∀ i, Matrix (Fin (r i)) ι K) :
    (universal A P).det ≠ 0 ↔ ∃ I : Finset κ, (border A P I).det ≠ 0 := by
  rw [universal, ← map_det', map_ne_zero_iff _ (IsFractionRing.injective _ _),
    det_iff_border hr A ha]

def orders (A : Matrix ι ι K) (P : ∀ i, Matrix (Fin (r i)) ι K) : Set ℕ :=
  {n | ∃ (J : Finset ι) (I : Finset κ), n = J.card ∧
    (border (A.submatrix (Subtype.val : ↥J → ι) Subtype.val)
      (cut P (Subtype.val : ↥J → ι)) I).det ≠ 0}

/-- The size parameter counts only the original principal indices. -/
theorem borderedRank (hr : ∀ i, r i = 1 ∨ r i = 2)
    (A : Matrix ι ι K) (ha : Aᵀ = A) (P : ∀ i, Matrix (Fin (r i)) ι K) :
    IsGreatest (orders A P) (universal A P).rank := by
  have he (J : Finset ι) (e := (Subtype.val : ↥J → ι)) :
      ((universal A P).submatrix e e).det ≠ 0 ↔
        ∃ I, (border (A.submatrix e e) (cut P e) I).det ≠ 0 := by
    rw [universal, submatrix_map, symbolic_cut]
    exact universal_det hr _ (by rw [transpose_submatrix, ha]) _
  constructor
  · obtain ⟨J,hJ,h⟩ := principal _ (universal_symm A ha P)
    obtain ⟨I,hh⟩ := (he J _).mp h
    exact ⟨J,I,hJ.symm,hh⟩
  · rintro n ⟨J,I,rfl,h⟩
    simpa only [Fintype.card_coe] using
      minor_le (universal A P) (Subtype.val : ↥J → ι) ((he J _).mpr ⟨I,h⟩)

open MvPolynomial in
omit [DecidableEq κ] [CharP K 2] in
theorem affine_le_universal (f : K →+* L) (A : Matrix ι ι K) (ha : Aᵀ = A)
    (P : ∀ i, Matrix (Fin (r i)) ι K) (t : κ → L) :
    (affine (A.map f) (fun i => (P i).map f) t).rank ≤ (universal A P).rank := by
  let g := eval₂Hom f t
  have he : (symbolic A P).map g = affine (A.map f) (fun i => (P i).map f) t := by
    rw [symbolic, affine_map]
    have h : (⇑g) ∘ (⇑C) = (⇑f) := by ext x; simp [g]
    simp only [Matrix.map_map, h, show ∀ i, g (X i) = t i by simp [g]]
  obtain ⟨J,hJ,h⟩ := principal _ (affine_symm (A.map f) (by rw [← transpose_map, ha])
    (fun i => (P i).map f) t)
  let e := (Subtype.val : ↥J → ι)
  have hx : ((universal A P).submatrix e e).det ≠ 0 := by
    rw [universal, submatrix_map, ← map_det', map_ne_zero_iff _ (IsFractionRing.injective _ _)]
    intro hz
    apply h
    rw [← he, submatrix_map, ← map_det', hz, map_zero]
  simpa only [Fintype.card_coe, hJ] using minor_le _ e hx

omit [DecidableEq κ] [Fintype κ] in
theorem finiteSlopes (hr : ∀ i, r i = 1 ∨ r i = 2)
    (A : Matrix ι ι K) (ha : Aᵀ = A) (P : ∀ i, Matrix (Fin (r i)) ι K)
    (S : Finset κ) (t : κ → K) :
    ∃ b : κ → K, (∀ i, b i = 0 ∨ b i = 1) ∧
      (A + ∑ i ∈ S, t i • pull (P i)).rank ≤ (A + ∑ i ∈ S, b i • pull (P i)).rank := by
  classical
  induction S using Finset.induction_on generalizing A with
  | empty => exact ⟨0, fun _ => Or.inl rfl, by simp⟩
  | @insert i S hi ih =>
    let M := A + ∑ j ∈ S, t j • pull (P j)
    have hm : Mᵀ = M := by simp [M, transpose_sum, ha, pull_symm]
    obtain ⟨J,hJ,h⟩ := principal (M + t i • pull (P i))
      (by rw [transpose_add, hm, transpose_smul, pull_symm])
    let e := (Subtype.val : ↥J → ι)
    have hk (z : K) : ((M + z • pull (P i)).submatrix e e).det =
        (M.submatrix e e).det + z ^ r i *
          (fromBlocks (M.submatrix e e) ((P i).submatrix id e)ᵀ ((P i).submatrix id e) 0).det := by
      have hs : (M + z • pull (P i)).submatrix e e =
          M.submatrix e e + z • pull ((P i).submatrix id e) := by
        ext a b
        simp only [submatrix_apply, Matrix.add_apply, Matrix.smul_apply, pull, Matrix.mul_apply,
          transpose_apply, id_eq]
      rw [hs, oneBlock (hr i) _ (by rw [transpose_submatrix, hm])]
    have hc : ∃ z : K, (z = 0 ∨ z = 1) ∧ ((M + z • pull (P i)).submatrix e e).det ≠ 0 := by
      by_cases h0 : (M.submatrix e e).det = 0
      · refine ⟨1, Or.inr rfl, ?_⟩
        rw [hk, h0, one_pow, one_mul, zero_add]
        intro hz
        apply h
        rw [hk, h0, hz, mul_zero, zero_add]
      · exact ⟨0, Or.inl rfl, by simpa using h0⟩
    obtain ⟨z, hz, hd⟩ := hc
    have hu := minor_le _ e hd
    rw [Fintype.card_coe, hJ] at hu
    obtain ⟨b,hb,hb'⟩ := ih (A + z • pull (P i))
      (by rw [transpose_add, ha, transpose_smul, pull_symm])
    refine ⟨Function.update b i z, fun j => ?_, ?_⟩
    · by_cases hji : j = i
      · simpa [hji] using hz
      · simpa [Function.update_of_ne hji] using hb j
    · have hs : ∑ j ∈ S, Function.update b i z j • pull (P j) =
          ∑ j ∈ S, b j • pull (P j) :=
        Finset.sum_congr rfl fun j hj => by
          rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Function.update_self, hs,
        add_comm (t i • pull (P i)), ← add_assoc, ← add_assoc]
      apply hu.trans
      rwa [add_right_comm] at hb'

end TwistCompatibility.Genus2.Minors
