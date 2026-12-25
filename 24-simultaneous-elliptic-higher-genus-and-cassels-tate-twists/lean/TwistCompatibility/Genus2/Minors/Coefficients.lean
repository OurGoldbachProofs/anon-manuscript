import TwistCompatibility.Genus2.Minors.Expansion

noncomputable section
namespace TwistCompatibility.Genus2.Minors
open Matrix MvPolynomial
open TwistCompatibility.Transfer (Bit)
variable {ι κ R L : Type} [CommRing R] [CommRing L] {r : κ → ℕ}

def exponent (r : κ → ℕ) (I : Finset κ) := ∑ i ∈ I, Finsupp.single i (r i)

theorem exponent_injective (hr : ∀ i, r i = 1 ∨ r i = 2) : Function.Injective (exponent r) := by
  classical
  intro I J h
  ext i
  have h' := DFunLike.congr_fun h i
  have hn : r i ≠ 0 := by rcases hr i with e|e <;> simp [e]
  simp only [exponent, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq'] at h'
  split at h' <;> split at h' <;> simp_all

theorem pureProduct (r : κ → ℕ) (I : Finset κ) (a : R) :
    (∏ i ∈ I, X i ^ r i) * C a = monomial (exponent r I) a := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [exponent, monomial_zero']
  | @insert i I hi ih =>
    rw [Finset.prod_insert hi, mul_assoc, ih, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    simp only [exponent, Finset.sum_insert hi]

theorem border_map (f : R →+* L) (A : Matrix ι ι R)
    (P : ∀ i, Matrix (Fin (r i)) ι R) (I : Finset κ) :
    (border A P I).map f = border (A.map f) (fun i => (P i).map f) I := by
  rw [border, fromBlocks_map, transpose_map, Matrix.map_zero _ (map_zero f)]
  rfl

variable [Fintype κ]

def affine (A : Matrix ι ι R) (P : ∀ i, Matrix (Fin (r i)) ι R) (t : κ → R) :=
  A + ∑ i, t i • pull (P i)

def symbolic (A : Matrix ι ι R) (P : ∀ i, Matrix (Fin (r i)) ι R) :
    Matrix ι ι (MvPolynomial κ R) :=
  affine (A.map C) (fun i => (P i).map C) X

def cut {τ : Type} (P : ∀ i, Matrix (Fin (r i)) ι R) (e : τ → ι) :=
  fun i => (P i).submatrix id e

theorem affine_symm (A : Matrix ι ι R) (ha : Aᵀ = A) (P : ∀ i, Matrix (Fin (r i)) ι R)
    (t : κ → R) : (affine A P t)ᵀ = affine A P t := by
  simp [affine, transpose_sum, ha, pull_symm]

theorem affine_map (f : R →+* L) (A : Matrix ι ι R) (P : ∀ i, Matrix (Fin (r i)) ι R)
    (t : κ → R) : (affine A P t).map f =
      affine (A.map f) (fun i => (P i).map f) (fun i => f (t i)) := by
  ext i j
  simp only [affine, map_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, map_add, map_sum, map_mul]
  simp_rw [← map_pull]
  rfl

theorem affine_cut {τ : Type} (e : τ → ι) (A : Matrix ι ι R)
    (P : ∀ i, Matrix (Fin (r i)) ι R) (t : κ → R) :
    (affine A P t).submatrix e e = affine (A.submatrix e e) (cut P e) t := by
  ext i j
  simp only [affine, Matrix.submatrix_apply, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, pull, Matrix.mul_apply, transpose_apply, cut, id_eq]

theorem symbolic_cut {τ : Type} (e : τ → ι) (A : Matrix ι ι R)
    (P : ∀ i, Matrix (Fin (r i)) ι R) :
    (symbolic A P).submatrix e e = symbolic (A.submatrix e e) (cut P e) := by
  rw [symbolic, affine_cut]
  rfl

variable [DecidableEq κ] [Fintype ι] [DecidableEq ι] [IsDomain R] [CharP R 2]

theorem polynomialExpansion (hr : ∀ i, r i = 1 ∨ r i = 2)
    (A : Matrix ι ι R) (ha : Aᵀ = A) (P : ∀ i, Matrix (Fin (r i)) ι R) :
    (symbolic A P).det =
      ∑ I : Finset κ, monomial (exponent r I) (border A P I).det := by
  rw [symbolic, affine, expansion hr _ (by rw [← transpose_map, ha]), Finset.powerset_univ]
  apply Finset.sum_congr rfl
  intro I _
  rw [← pureProduct, map_det', border_map]

/-- Coefficient at the exponent which selects the whole block at each site in I. -/
theorem coefficient (hr : ∀ i, r i = 1 ∨ r i = 2)
    (A : Matrix ι ι R) (ha : Aᵀ = A) (P : ∀ i, Matrix (Fin (r i)) ι R) (I : Finset κ) :
    (symbolic A P).det.coeff (exponent r I) = (border A P I).det := by
  rw [polynomialExpansion hr A ha, coeff_sum]
  simp [coeff_monomial, (exponent_injective hr).eq_iff]

omit [Fintype ι] [DecidableEq ι] in
theorem principalCoefficient {τ : Type} [Fintype τ] [DecidableEq τ] (e : τ → ι)
    (hr : ∀ i, r i = 1 ∨ r i = 2) (A : Matrix ι ι R) (ha : Aᵀ = A)
    (P : ∀ i, Matrix (Fin (r i)) ι R) (I : Finset κ) :
    ((symbolic A P).submatrix e e).det.coeff (exponent r I) =
      (border (A.submatrix e e) (cut P e) I).det := by
  rw [symbolic_cut, coefficient hr _ (by rw [transpose_submatrix, ha])]

theorem det_iff_border (hr : ∀ i, r i = 1 ∨ r i = 2)
    (A : Matrix ι ι R) (ha : Aᵀ = A) (P : ∀ i, Matrix (Fin (r i)) ι R) :
    (symbolic A P).det ≠ 0 ↔ ∃ I : Finset κ, (border A P I).det ≠ 0 := by
  constructor
  · intro h
    by_contra! hu
    exact h (by simp [polynomialExpansion hr A ha P, hu])
  · rintro ⟨I,h⟩ hz
    exact h (by rw [← coefficient hr A ha, hz]; simp)

end TwistCompatibility.Genus2.Minors
