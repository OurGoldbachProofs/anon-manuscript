import AlgebraicLifting.ProjectiveEq.TranslatedBernstein
import AlgebraicLifting.ProjectiveEq.LocalShift

/-! Exact multiprojective Bézout for finite intersections, including nonreduced points. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.ProjectiveEq

open MvPolynomial MixedVolume Projective Intersection Finset

variable {ι β K : Type} [Field K] [IsAlgClosed K] [Fintype ι] [Fintype β] [DecidableEq β]
  {τ : ι → β} {f : ι → MvPolynomial (β ⊕ ι) K} {d : ι → β → ℕ}
  {a : β ⊕ ι → K}

theorem Covers.chart_equality (ha : Covers τ f a)
    (hf : ∀ i, BlockHomogeneous (Sum.elim id τ) (d i) (f i)) :
    ∃ S : Finset (β ⊕ ι → K),
      (∀ x, x ∈ S ↔ ∀ i, eval x (chartRows (Sum.elim id τ) f a i) = 0) ∧
      (∑ x ∈ S, multiplicity (chartRows (Sum.elim id τ) f a) x) = multihomCoeff τ d := by
  classical
  obtain ⟨c,hc⟩ := ha.translate hf
  obtain ⟨Z,hz,hm⟩ := moved_equality hf ha hc
  refine ⟨Z.image (fun x => x+c),fun x => ?_,?_⟩
  · rw [mem_image]
    constructor
    · rintro ⟨y,hy,rfl⟩ i
      rw [← eval_shift]
      exact ((hz y).mp hy).2 i
    intro hx
    refine ⟨x-c,(hz _).mpr ⟨fun i => sub_ne_zero.mpr (hc x hx i), fun i => ?_⟩,sub_add_cancel _ _⟩
    rw [movedRows,eval_shift,sub_add_cancel]
    exact hx i
  rw [sum_image (fun _ _ _ _ h => add_right_cancel h), ← hm]
  exact sum_congr rfl fun x _ => (shift_multiplicity _ c x).symm

theorem Covers.class_equality (ha : Covers τ f a)
    (hf : ∀ i, BlockHomogeneous (Sum.elim id τ) (d i) (f i))
    (Z : Finset (IsolatedPoint τ f)) (hZ : ∀ p, p ∈ Z) :
    ∑ p ∈ Z, pointLength hf p = multihomCoeff τ d := by
  classical
  obtain ⟨S,hs,hm⟩ := ha.chart_equality hf
  let t := Sum.elim id τ
  let y (p : IsolatedPoint τ f) := Projective.normalize t a p.out.val.1
  have hn (p : IsolatedPoint τ f) := ha _ (zero_of_isolated hf p.out.property)
  have hz (p : IsolatedPoint τ f) :
      ∀ i, eval (y p) (chartRows t f a i) = 0 :=
    normalize_zero hf (hn p) (zero_of_isolated hf p.out.property)
  rw [← hm]
  apply sum_bij (fun p _ => y p)
  · exact fun p _ => (hs _).mpr (hz p)
  · intro p _ q _ hpq
    exact (Quotient.out_equiv_out (s := pointRelation τ f)).mp
      (proportional_of_normalize_eq (hn p) (hn q) hpq)
  · intro x hx
    have hx' := (hs _).mp hx
    have hi : IsIsolatedIn τ f x a := by
      refine ⟨ha _ (of_chart hx'),?_⟩
      rw [normalize_self (chart_normal hx')]
      exact ha.isolated hf hx'
    let r : IsolatedRepresentative τ f := ⟨(x,a),hi⟩
    let p : IsolatedPoint τ f := Quotient.mk (pointRelation τ f) r
    have he : Proportional t p.out.val.1 x :=
      Quotient.exact (s := pointRelation τ f) p.out_eq
    have he' := normalize_proportional a a he
    rw [normalize_self (chart_normal hx')] at he'
    exact ⟨p,hZ p,normalized_eq (chart_normal (hz p)) (chart_normal hx') he'⟩
  intro p _
  rw [pointLength_out]
  exact projMultiplicity_independent hf p.out.property (hn p)

/-- The finiteness assumption concerns *all* projective solutions.
The length is the intrinsic chart-independent length of the existing isolated-point API. -/
theorem multiprojective_bezout_eq
    (hf : ∀ i, BlockHomogeneous (Sum.elim id τ) (d i) (f i))
    (h : Finite (ZeroLocus τ f)) (Z : Finset (IsolatedPoint τ f)) (hZ : ∀ p, p ∈ Z) :
    ∑ p ∈ Z, pointLength hf p = multihomCoeff τ d := by
  obtain ⟨a,ha⟩ := chart_of_finite h
  exact ha.class_equality hf Z hZ

theorem multiprojective_bezout_all
    (hf : ∀ i, BlockHomogeneous (Sum.elim id τ) (d i) (f i))
    (h : Finite (ZeroLocus τ f)) :
    ∃ Z : Finset (IsolatedPoint τ f), (∀ p, p ∈ Z) ∧
      ∑ p ∈ Z, pointLength hf p = multihomCoeff τ d := by
  classical
  have := (finite_isolated_points hf).1
  let _ := Fintype.ofFinite (IsolatedPoint τ f)
  exact ⟨univ,mem_univ,multiprojective_bezout_eq hf h _ mem_univ⟩

end AlgebraicLifting.ProjectiveEq
