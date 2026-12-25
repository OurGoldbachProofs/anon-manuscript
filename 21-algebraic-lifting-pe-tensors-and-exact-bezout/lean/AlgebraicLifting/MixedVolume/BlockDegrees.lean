import AlgebraicLifting.MixedVolume.BlockVolume
import AlgebraicLifting.MixedVolume.Slices
import AlgebraicLifting.Core.UnroundedWeighted
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! # Block degrees and rescaling of multihomogeneous forms -/

noncomputable section
namespace AlgebraicLifting.MixedVolume
open Finset MvPolynomial
variable {γ β K L : Type} [Field K] [Field L] [DecidableEq β]

def blockWeight (τ : γ → β) (j : β) (i : γ) : ℕ := if τ i = j then 1 else 0

def blockDegree (τ : γ → β) (j : β) (p : MvPolynomial γ K) :=
  weightedTotalDegree (blockWeight τ j) p

def BlockHomogeneous (τ : γ → β) (d : β → ℕ) (p : MvPolynomial γ K) : Prop :=
  ∀ j, p.IsWeightedHomogeneous (blockWeight τ j) (d j)

theorem BlockHomogeneous.map {τ : γ → β} {d : β → ℕ} {p : MvPolynomial γ K}
    (h : BlockHomogeneous τ d p) (e : K →+* L) :
    BlockHomogeneous τ d (MvPolynomial.map e p) := by
  intro j m hm
  exact h j (mem_support_iff.mp (support_map_subset e p (mem_support_iff.mpr hm)))

theorem BlockHomogeneous.degree {τ : γ → β} {d : β → ℕ} {p : MvPolynomial γ K}
    (h : BlockHomogeneous τ d p) (j : β) : blockDegree τ j p ≤ d j :=
  Finset.sup_le fun _ hm => (h j (mem_support_iff.mp hm)).le

variable [Fintype γ]

theorem blockWeight_sum (τ : γ → β) (j : β) (m : γ →₀ ℕ) :
    Finsupp.weight (blockWeight τ j) m = ∑ i : {i // τ i = j}, m i := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [smul_eq_mul, blockWeight, mul_ite, mul_one, mul_zero, ← sum_filter]
  exact sum_subtype _ (by simp) _

theorem blockDegree_iff (τ : γ → β) (d : β → ℕ) (p : MvPolynomial γ K) :
    (∀ j, blockDegree τ j p ≤ d j) ↔ p ∈ slice K (blockPoly τ d) := by
  rw [mem_slice]
  constructor
  · intro h m hm
    apply (mem_blockPoly_iff _ _ _).mpr
    intro j
    rw [← blockWeight_sum]
    exact (le_weightedTotalDegree _ hm).trans (h j)
  · intro h j
    apply Finset.sup_le
    intro m hm
    rw [blockWeight_sum]
    exact (mem_blockPoly_iff _ _ _).mp (h m hm) j

/-- Euler identity at a zero, valid in arbitrary characteristic. -/
theorem BlockHomogeneous.euler {τ : γ → β} {d : β → ℕ} {p : MvPolynomial γ K}
    (h : BlockHomogeneous τ d p) {x : γ → K} (hx : eval x p = 0) (j : β) :
    (∑ i, eval x (pderiv i p) * ((blockWeight τ j i : K) * x i)) = 0 := by
  have he := congrArg (eval x) (h j).sum_weight_X_mul_pderiv
  simp only [map_sum, nsmul_eq_mul, map_mul, map_natCast, eval_X, hx, mul_zero] at he
  refine Eq.trans (sum_congr rfl fun i _ => ?_) he
  ring

variable [Fintype β]

def rescale (τ : γ → β) (c : β → K) (x : γ → K) (i : γ) := c (τ i) * x i

theorem BlockHomogeneous.eval_rescale {τ : γ → β} {d : β → ℕ} {p : MvPolynomial γ K}
    (h : BlockHomogeneous τ d p) (c : β → K) (x : γ → K) :
    eval (rescale τ c x) p = (∏ j, c j ^ d j) * eval x p := by
  conv =>
    lhs
    rw [p.as_sum]
  conv =>
    rhs
    arg 2
    rw [p.as_sum]
  rw [map_sum, map_sum, mul_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [eval_monomial, eval_monomial, Finsupp.prod_fintype _ _ (by simp),
    Finsupp.prod_fintype _ _ (by simp)]
  have he : (∏ i, c (τ i) ^ m i) = ∏ j, c j ^ d j := by
    rw [← Fintype.prod_fiberwise τ (fun i => c (τ i) ^ m i)]
    refine prod_congr rfl fun j _ => ?_
    have hj (i : {i // τ i = j}) : τ i = j := i.property
    simp only [hj, prod_pow_eq_pow_sum, ← blockWeight_sum, h j (mem_support_iff.mp hm)]
  simp only [rescale, mul_pow, prod_mul_distrib, he]
  ring

/-- Differentiate the rescaling identity in the polynomial ring. There
is no division by a coordinate of the point. -/
theorem BlockHomogeneous.pderiv_rescale [Infinite K]
    {τ : γ → β} {d : β → ℕ} {p : MvPolynomial γ K}
    (h : BlockHomogeneous τ d p) (c : β → K) (x : γ → K) (i : γ) :
    eval (rescale τ c x) (pderiv i p) * c (τ i) =
      (∏ j, c j ^ d j) * eval x (pderiv i p) := by
  classical
  let g := fun k => C (c (τ k)) * (X k : MvPolynomial γ K)
  have hg (k : γ) : pderiv i (g k) = bind₁ g (pderiv i (X k)) * C (c (τ i)) := by
    by_cases hk : k = i
    · subst k
      simp [g]
    simp [g, pderiv_X, Pi.single_eq_of_ne hk]
  have he (z : γ → K) : eval z ∘ g = rescale τ c z := by
    funext k
    simp [g, rescale]
  have hp : bind₁ g p = C (∏ j, c j ^ d j) * p := by
    apply MvPolynomial.funext
    intro z
    rw [Core.coverEval, he, h.eval_rescale, map_mul, eval_C]
  have hd := congrArg (eval x) (congrArg (pderiv i) hp)
  rwa [Core.coverJacobian g i _ hg, pderiv_mul, pderiv_C, zero_mul, zero_add,
    map_mul, Core.coverEval, he, eval_C, map_mul, eval_C] at hd

end AlgebraicLifting.MixedVolume
