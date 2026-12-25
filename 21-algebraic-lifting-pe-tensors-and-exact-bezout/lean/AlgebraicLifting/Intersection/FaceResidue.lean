import AlgebraicLifting.Intersection.FaceCharacter
import AlgebraicLifting.Intersection.FaceValuationSigns

/-! # Reduction of a row with a valuation-dependent scalar factor -/
noncomputable section
namespace AlgebraicLifting.Intersection
open MvPolynomial MixedVolume IsLocalRing

variable {ι K F D : Type} [Fintype ι] [Field K] [Field F] [Algebra K F]
    (A : ValuationSubring F) [A.valuation.IsTrivialOn K]
    [Field D] [Algebra (ResidueField A) D] [Algebra K D]
    [IsScalarTower K (ResidueField A) D]
    (χ : F →*₀ D)
    (hχ : ∀ a : A, A.valuation (a : F) = 1 →
      χ (a : F) = algebraMap (ResidueField A) D (residue A a))

include hχ in
theorem residue_term (z : F) (x : ι → F) (d : ι →₀ ℕ) (c : K)
    (h : A.valuation (z * ∏ j, x j ^ d j) ≤ 1) :
    ∃ a : A, A.subtype a = z * aeval x (monomial d c) ∧
      algebraMap (ResidueField A) D (residue A a) =
        if A.valuation (z * ∏ j, x j ^ d j) = 1 then
          χ z * aeval (χ ∘ x) (monomial d c) else 0 := by
  let b : A := ⟨_, A.mem_of_valuation_le_one _ h⟩
  refine ⟨algebraMap K A c * b,?_,?_⟩
  · rw [map_mul,aeval_monomial,Finsupp.prod_fintype _ _ (by simp)]
    exact mul_left_comm _ _ _
  rw [map_mul,map_mul]
  split
  · next he =>
    rw [← hχ b he,aeval_monomial,Finsupp.prod_fintype _ _ (by simp),
      IsScalarTower.algebraMap_apply K (ResidueField A) D c]
    change _ * χ (z * ∏ j, x j ^ d j) =
      χ z * (_ * ∏ j, χ (x j) ^ d j)
    rw [map_mul,map_prod]
    simp_rw [map_pow]
    exact mul_left_comm _ _ _
  · next hn =>
    have hb : residue A b = 0 :=
      (residue_eq_zero_iff _).mpr ((A.valuation_lt_one_iff _).mpr (lt_of_le_of_ne h hn))
    rw [hb,map_zero,mul_zero]

include hχ in
theorem residue_initial (P : MixedVolume.Poly ι) (p : MvPolynomial ι K)
    (z : F) (x : ι → F) (w : ι → ℤ) (hz0 : z ≠ 0)
    (hle : ∀ d ∈ p.support, A.valuation (z * ∏ j, x j ^ d j) ≤ 1)
    (he : ∀ d ∈ p.support, A.valuation (z * ∏ j, x j ^ d j) = 1 ↔
      embed d ∈ lowerFace P w)
    (hf : A.valuation (z * aeval x p) < 1) :
    aeval (χ ∘ x) (initialForm P w p) = 0 := by
  classical
  choose! a ha hr using fun (d : ι →₀ ℕ) (hd : d ∈ p.support) =>
    residue_term A χ hχ z x d (p.coeff d) (hle d hd)
  have hv : A.subtype (∑ d ∈ p.support, a d) = z * aeval x p := by
    conv_rhs => rw [p.as_sum]
    rw [map_sum,map_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl ha
  have hz : residue A (∑ d ∈ p.support, a d) = 0 := by
    rw [residue_eq_zero_iff,A.valuation_lt_one_iff]
    change A.valuation (A.subtype (∑ d ∈ p.support, a d)) < 1
    rwa [hv]
  suffices h : χ z * aeval (χ ∘ x) (initialForm P w p) = 0 from
    (mul_eq_zero.mp h).resolve_left ((map_ne_zero χ).mpr hz0)
  apply Eq.trans _ (show algebraMap (ResidueField A) D
    (residue A (∑ d ∈ p.support, a d)) = 0 by rw [hz,map_zero])
  rw [initialForm,map_sum,Finset.sum_filter,Finset.mul_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases h : embed d ∈ lowerFace P w <;>
    simp only [hr d hd, he d hd, h, ↓reduceIte,mul_zero]

end AlgebraicLifting.Intersection
