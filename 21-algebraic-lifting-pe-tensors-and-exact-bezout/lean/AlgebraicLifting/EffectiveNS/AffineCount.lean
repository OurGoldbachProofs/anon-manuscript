import AlgebraicLifting.EffectiveNS.AffineChart

/-! No zeros at infinity imply a finite affine intersection of the
full Bézout length. In particular a square system of positive degrees
over an algebraically closed field cannot give a certificate of unity. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.EffectiveNS

open MvPolynomial Projective Projective.Facet ProjectiveEq MixedVolume Finset

variable {ι K : Type} [Field K] [DecidableEq ι]

theorem affine_freePart (y : ι → K) :
    freePart (label ι) Sum.inl (affinePoint y) = y := by
  ext i
  simp [freePart,switch,affinePoint]

variable [Fintype ι]
  {d : ι → ℕ} {f : ι → MvPolynomial ι K}

theorem affine_covers (hf : ∀ i, (f i).totalDegree ≤ d i)
    (hz : ∀ y : ι → K, y ≠ 0 → ∃ i, eval y (homogeneousComponent (d i) (f i)) ≠ 0) :
    Covers (label ι) (completion d f) (ordinary ι K) := by
  intro x hx
  have hk (j : Unit) : Sum.elim id (label ι) (Sum.inl j) = j := rfl
  have h := projective_zero_iff.mp hx
  exact (standard_open hk x).mpr (fun _ => in_affine_chart hf hz h.1 h.2)

theorem chart_iff_affine (d : ι → ℕ) (f : ι → MvPolynomial ι K) (x : Unit ⊕ ι → K) :
    (∀ j, eval x (standardRows (label ι) Sum.inl (completion d f) j) = 0) ↔
      x (.inl ()) = 1 ∧ ∀ i, eval (freePart (label ι) Sum.inl x) (f i) = 0 := by
  have hk (j : Unit) : Sum.elim id (label ι) (Sum.inl j) = j := rfl
  constructor
  · intro hx
    have he : x (.inl ()) = 1 := (standardSum hk x ()).symm.trans (chart_normal hx ())
    exact ⟨he,fun i => (eval_affine (d i) (f i) he).symm.trans (hx (.inr i))⟩
  rintro ⟨he,h⟩
  exact Projective.chart_zero (fun j => (standardSum hk x j).trans he)
    (fun i => (eval_affine (d i) (f i) he).trans (h i))

variable [IsAlgClosed K]

/-- All affine roots are isolated, including multiple roots and roots
on coordinate hyperplanes. The terms here are the affine local lengths. -/
theorem affine_count (hf : ∀ i, (f i).totalDegree ≤ d i)
    (hz : ∀ y : ι → K, y ≠ 0 → ∃ i, eval y (homogeneousComponent (d i) (f i)) ≠ 0) :
    ∃ Z : Finset (ι → K), (∀ x, x ∈ Z ↔ ∀ i, eval x (f i) = 0) ∧
      (∀ x ∈ Z, IsIsolatedZero f x) ∧
      (∑ x ∈ Z, multiplicity f x) = ∏ i, d i := by
  classical
  have hk (j : Unit) : Sum.elim id (label ι) (Sum.inl j) = j := rfl
  have he : affineRows (label ι) Sum.inl (completion d f) = f :=
    funext fun i => dehom_complete (d i) (f i)
  have hF := homogeneous_family (f := completion d f)
    (fun i => complete_homogeneous (hf i))
  have hc := affine_covers hf hz
  obtain ⟨S,hS,hm⟩ := hc.chart_equality hF
  let u := freePart (label ι) Sum.inl (K := K)
  have hs (x) (hx : x ∈ S) := (chart_iff_affine d f x).mp ((hS x).mp hx)
  refine ⟨S.image u,?_,?_,?_⟩
  · intro y
    rw [mem_image]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (hs x hx).2
    intro hy
    exact ⟨affinePoint y,(hS _).mpr ((chart_iff_affine _ _ _).mpr
      ⟨rfl,by rw [affine_freePart]; exact hy⟩),affine_freePart y⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have h := (dehom_isolated_iff hk (fun _ => (hs x hx).1) (completion d f)).mp
      (hc.isolated hF ((hS x).mp hx))
    rw [he] at h
    exact h
  have hi : Set.InjOn u S := by
    intro x hx y hy h
    funext j
    cases j with
    | inl j => cases j; exact (hs x hx).1.trans (hs y hy).1.symm
    | inr i => simpa [u,freePart,switch] using congrFun h i
  rw [sum_image hi,← single_coefficient d,← hm]
  apply sum_congr rfl
  intro x hx
  obtain ⟨e⟩ := dehom_local_equiv hk (fun _ => (hs x hx).1) (completion d f)
  rw [he] at e
  exact e.toLinearEquiv.finrank_eq.symm

/-- The square affine system has a root under the positive degree
hypotheses. This is stronger than a counterexample to bounded membership. -/
theorem affine_has_root (hd : ∀ i, 0 < d i) (hf : ∀ i, (f i).totalDegree ≤ d i)
    (hz : ∀ y : ι → K, y ≠ 0 → ∃ i, eval y (homogeneousComponent (d i) (f i)) ≠ 0) :
    ∃ x : ι → K, ∀ i, eval x (f i) = 0 := by
  obtain ⟨Z,hZ,_,hm⟩ := affine_count hf hz
  have h : Z.Nonempty := by
    by_contra! h
    rw [h,sum_empty] at hm
    exact (prod_pos (fun i _ => hd i)).ne hm
  obtain ⟨x,hx⟩ := h
  exact ⟨x,(hZ x).mp hx⟩

theorem affine_span_ne_top (hd : ∀ i, 0 < d i) (hf : ∀ i, (f i).totalDegree ≤ d i)
    (hz : ∀ y : ι → K, y ≠ 0 → ∃ i, eval y (homogeneousComponent (d i) (f i)) ≠ 0) :
    Ideal.span (Set.range f) ≠ ⊤ := by
  obtain ⟨x,hx⟩ := affine_has_root hd hf hz
  intro h
  have hm : (1 : MvPolynomial ι K) ∈ Ideal.span (Set.range f) := h.symm ▸ Submodule.mem_top
  obtain ⟨g,hg⟩ := Ideal.mem_span_range_iff_exists_fun.mp hm
  have he := congrArg (eval x) hg
  simp [hx] at he

end AlgebraicLifting.EffectiveNS
