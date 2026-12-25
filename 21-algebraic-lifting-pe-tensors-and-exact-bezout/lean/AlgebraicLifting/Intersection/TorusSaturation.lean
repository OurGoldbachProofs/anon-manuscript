import AlgebraicLifting.Intersection.FaceBasic
import AlgebraicLifting.MixedVolume.LocalInterpolation
import Mathlib.RingTheory.Nullstellensatz

/-! # Recovering the torus ideal from its local reductions

Nullstellensatz is applied to the colon by the test polynomial.
Only the coordinate product is raised to a power, so the resulting
membership preserves nilpotents in the local intersection algebras.
-/

noncomputable section
namespace AlgebraicLifting.Intersection
open MixedVolume MvPolynomial Finset

variable {ι K : Type} [Field K]

theorem local_multiplier (f : ι → MvPolynomial ι K) (p : MvPolynomial ι K) (x : ι → K)
    (h : localReduction f x p = 0) :
    ∃ q : MvPolynomial ι K, eval x q ≠ 0 ∧ q * p ∈ Ideal.span (Set.range f) := by
  rw [localReduction_zero, equationIdeal,
    IsLocalization.algebraMap_mem_map_algebraMap_iff (pointIdeal x).primeCompl] at h
  obtain ⟨q,hq,hm⟩ := h
  exact ⟨q,fun e => hq (RingHom.mem_ker.mpr e),hm⟩

theorem torus_saturation [Fintype ι] [IsAlgClosed K] (f : ι → MvPolynomial ι K)
    (p : MvPolynomial ι K) (h : ∀ x, TorusZero f x → localReduction f x p = 0) :
    ∃ n : ℕ, (∏ i : ι, X i)^n * p ∈ Ideal.span (Set.range f) := by
  let I := Ideal.span (Set.range f)
  let J := Submodule.colon I (Ideal.span {p} : Ideal (MvPolynomial ι K))
  have hm (q : MvPolynomial ι K) : q ∈ J ↔ q*p ∈ I := Ideal.mem_colon_span_singleton
  have hr : (∏ i : ι, X i) ∈ J.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K)]
    intro x hx
    have hz (q) (hq : q ∈ J) : eval x q = 0 := by
      rw [← aeval_eq_eval]
      exact hx _ hq
    by_cases ht : ∀ i, x i ≠ 0
    · have hf : TorusZero f x := ⟨ht,fun i => hz _ ((hm _).mpr
        (I.mul_mem_right p (Ideal.subset_span (Set.mem_range_self i))))⟩
      obtain ⟨q,hq,he⟩ := local_multiplier f p x (h x hf)
      exact False.elim (hq (hz q ((hm q).mpr he)))
    push Not at ht
    obtain ⟨i,hi⟩ := ht
    rw [map_prod]
    exact prod_eq_zero (mem_univ i) (by rw [aeval_X,hi])
  obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp hr
  exact ⟨n,(hm _).mp hn⟩

end AlgebraicLifting.Intersection
