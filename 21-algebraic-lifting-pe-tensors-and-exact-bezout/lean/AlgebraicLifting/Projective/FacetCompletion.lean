import AlgebraicLifting.Projective.AffineChart
import AlgebraicLifting.Intersection.BernsteinEquality
import AlgebraicLifting.MixedVolume.BlockSimplex

/-! # The homogeneous completion of a simplex-supported affine system -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Projective

open MvPolynomial MixedVolume

namespace Facet
open Intersection Finset
open scoped Pointwise

variable {ι K : Type} [Field K] [Fintype ι]

abbrev label (ι : Type) : ι → Unit := fun _ => ()

def completeExponent (d : ℕ) (e : ι →₀ ℕ) : Unit ⊕ ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (fun _ => d - ∑ j, e j) e)

theorem exponent_left (d : ℕ) (e : ι →₀ ℕ) (j : Unit) :
    completeExponent d e (.inl j) = d - ∑ i, e i := rfl

theorem exponent_right (d : ℕ) (e : ι →₀ ℕ) (i : ι) :
    completeExponent d e (.inr i) = e i := rfl

def complete (d : ℕ) (p : MvPolynomial ι K) : MvPolynomial (Unit ⊕ ι) K :=
  ∑ e ∈ p.support, monomial (completeExponent d e) (p.coeff e)

theorem total_exponent {d : ℕ} {e : ι →₀ ℕ} (h : ∑ i, e i ≤ d) :
    ∑ k, completeExponent d e k = d := by
  rw [Fintype.sum_sum_type, Fintype.sum_unique]
  simp only [exponent_left, exponent_right, Nat.sub_add_cancel h]

variable [DecidableEq ι] {P : MixedVolume.Poly ι} {d : ℕ} {p : MvPolynomial ι K}

theorem simplex_membership (hP : P.body = (d : ℝ) • unitSimplex ι) (e : ι → ℕ) :
    embed e ∈ P.body ↔ ∑ i, e i ≤ d := by
  rw [hP, simplex_dilate, mem_blockPoly_iff]
  have he (j : Unit) : ∑ i : {i : ι // () = j}, e i = ∑ i, e i := by
    cases j
    exact (sum_subtype univ (fun i => by simp) e).symm
  simp only [he, forall_const]

theorem homogeneous (hP : P.body = (d : ℝ) • unitSimplex ι)
    (hp : p ∈ MixedVolume.slice K P.body) :
    BlockHomogeneous (Sum.elim id (label ι)) (fun _ => d) (complete d p) := by
  intro j
  apply IsWeightedHomogeneous.sum
  intro e he
  apply isWeightedHomogeneous_monomial
  have hs := (simplex_membership hP e).mp (mem_slice.mp hp e he)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [smul_eq_mul, blockWeight, Subsingleton.elim (Sum.elim id (label ι) _) j,
    ↓reduceIte, mul_one, total_exponent hs]

def affinePoint (x : ι → K) : Unit ⊕ ι → K := Sum.elim (fun _ => 1) x

theorem dehom_complete (d : ℕ) (p : MvPolynomial ι K) :
    dehom (label ι) Sum.inl (complete d p) = p := by
  rw [complete, map_sum]
  conv_rhs => rw [p.as_sum]
  apply sum_congr rfl
  intro e _
  have hs (i : Unit ⊕ ι) : switch (label ι) Sum.inl i = i := by simp [switch]
  rw [dehom, aeval_monomial, monomial_eq, Finsupp.prod_fintype _ _ (by simp),
    Finsupp.prod_fintype _ _ (by simp), Fintype.prod_sum_type, Fintype.prod_unique]
  simp only [hs, Sum.elim_inl, Sum.elim_inr, one_pow, one_mul, exponent_right]
  rfl

theorem affine_coordinates (x : ι → K) :
    affineCoordinates (label ι) Sum.inl (affinePoint x) = x := by
  have hk (j : Unit) : Sum.elim id (label ι) (Sum.inl j) = j := rfl
  funext i
  rw [affineCoordinates, freePart, normalize, rescale, standardSum hk]
  simp [affinePoint, switch]

end Facet

end AlgebraicLifting.Projective
