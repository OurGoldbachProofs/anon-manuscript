import AlgebraicLifting.MixedVolume.Bernstein
import AlgebraicLifting.MixedVolume.BlockProjective

/-! # Affine and multiprojective multihomogeneous Bézout inequalities -/

noncomputable section
namespace AlgebraicLifting.MixedVolume
open MvPolynomial
variable {ι β K : Type} [Field K] [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]

/-- Any partition of the variables and independent degree caps for each
row and block. No smoothness is assumed away from the counted points. -/
theorem multihomBezout (τ : ι → β) (d : ι → β → ℕ) (f : ι → MvPolynomial ι K)
    (hd : ∀ i j, blockDegree τ j (f i) ≤ d i j) :
    Finite (Core.SimpleZeros f) ∧ Nat.card (Core.SimpleZeros f) ≤ multihomCoeff τ d := by
  choose V hv he using fun i => blockPoly_hull τ (d i)
  let P (i) : Poly ι := ⟨V i, ⟨0, hv i⟩⟩
  have hp (i) : (P i).body = blockPoly τ (d i) := (he i).symm
  have hs (i) : f i ∈ slice K (P i).body := by
    rw [hp, ← blockDegree_iff]
    exact hd i
  obtain ⟨hf, h⟩ := affineBKK P f hs (fun i => by rw [hp]; exact zero_mem_blockPoly _ _)
  simp_rw [hp, mixedVolume_blocks] at h
  exact ⟨hf, Nat.cast_le.mp h⟩

/-- Simple zeros in a product of projective spaces. The label function
partitions the free coordinates. One homogeneous coordinate is adjoined
to each block, with the row degrees unchanged. -/
theorem projectiveBezout (τ : ι → β) (d : ι → β → ℕ) (f : ι → MvPolynomial (β ⊕ ι) K)
    (hf : ∀ i, BlockHomogeneous (Sum.elim id τ) (d i) (f i)) :
    Finite (SimpleProjectiveZeros τ f) ∧
      Nat.card (SimpleProjectiveZeros τ f) ≤ multihomCoeff τ d := by
  refine Core.finiteOfFamily _ _ ?_
  intro S _ x hx
  let u : S → SimpleRepresentative τ f := fun s => Quotient.out (x s)
  have hu (s r : S) (h : Proportional (Sum.elim id τ) (u s).val (u r).val) : s = r :=
    hx ((Quotient.out_equiv_out (s := projectiveRelation τ f)).mp h)
  obtain ⟨F, hF, ⟨a⟩⟩ := projective_chart (algebraMap K (AlgebraicClosure K)) τ d f hf u hu
  obtain ⟨hfin, hle⟩ := multihomBezout (Sum.elim id τ)
    (Sum.elim (fun j => Pi.single j 1) d) F hF
  rw [chart_coefficient] at hle
  rw [← Nat.card_eq_fintype_card]
  exact (Nat.card_le_card_of_injective a a.injective).trans hle

end AlgebraicLifting.MixedVolume
