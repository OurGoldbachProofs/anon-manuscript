import AlgebraicLifting.Projective.FacetDeficit

/-! # Identifying all boundary strata with all bad simplex faces -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Projective

open MvPolynomial MixedVolume

namespace Facet
open Intersection Finset
open scoped Pointwise

variable {ι K : Type} [Field K]

/-- Record the missing coordinates by a zero-one weight. Subtract its
homogenizing-coordinate weight before returning to the affine lattice. -/
theorem boundary_representation {y : Unit ⊕ ι → K}
    (hz : ∃ j, y j = 0) (hn : ∃ j, y j ≠ 0) :
    ∃ (w : ι → ℤ) (b : ℤ) (x : ι → K) (c : Unit → K),
      w ≠ 0 ∧ IsMinimum w b ∧ (∀ i, x i ≠ 0) ∧
      boundary w b x = rescale (Sum.elim id (label ι)) c y := by
  classical
  let t : Unit ⊕ ι → ℤ := fun j => if y j = 0 then 1 else 0
  let b := -t (.inl ())
  let w := fun i => t (.inr i) + b
  let u := y (.inl ())
  let c := if u = 0 then (1 : K) else u⁻¹
  let x := fun i => if y (.inr i) = 0 then 1 else c * y (.inr i)
  have hc : c ≠ 0 := by
    unfold c
    split
    · exact one_ne_zero
    exact inv_ne_zero (by assumption)
  have hw (j) : weight w j = t j + b := by
    cases j with
    | inl j => cases j; simp [weight,b]
    | inr i => rfl
  obtain ⟨j,hj⟩ := hz
  obtain ⟨k,hk⟩ := hn
  have hj' : weight w j = 1 + b := by rw [hw]; simp [t,hj]
  have hk' : weight w k = b := by rw [hw]; simp [t,hk]
  refine ⟨w,b,x,fun _ => c,?_,⟨?_,k,hk'⟩,?_,?_⟩
  · intro he
    have h0 (l) : weight w l = 0 := by rw [he]; cases l <;> rfl
    rw [h0] at hj' hk'
    omega
  · intro i
    rw [hw]
    exact le_add_of_nonneg_left (by unfold t; split <;> decide)
  · intro i
    unfold x
    split
    · exact one_ne_zero
    exact mul_ne_zero hc (by assumption)
  funext l
  rw [boundary, hw, rescale]
  by_cases hl : y l = 0
  · simp [t,hl]
  rw [show t l = 0 by simp [t,hl],zero_add,ite_eq_left rfl]
  cases l with
  | inl j =>
    cases j
    have hu : u ≠ 0 := hl
    change 1 = c * u
    rw [show c = u⁻¹ from ite_eq_right hu, inv_mul_cancel₀ hu]
  | inr i => exact ite_eq_right hl

variable [Fintype ι] [DecidableEq ι] {f : ι → MvPolynomial ι K}
  {P : ι → MixedVolume.Poly ι} {d : ι → ℕ}

/-- No isolation assumption is necessary for this equivalence, and
the field need not be algebraically closed. -/
theorem bad_iff_boundary (hP : ∀ i, (P i).body = (d i : ℝ) • unitSimplex ι)
    (hs : ∀ i, f i ∈ MixedVolume.slice K (P i).body) :
    ¬ BernsteinCondition P f ↔
      ∃ y, (∃ j, y j = 0) ∧ (∃ j, y j ≠ 0) ∧ ∀ i, eval y (completion d f i) = 0 := by
  refine ⟨bad_boundary hP hs,?_⟩
  rintro ⟨y,hz,hn,hy⟩ hc
  obtain ⟨w,b,x,c,hw,hb,hx,he⟩ := boundary_representation hz hn
  refine hc w hw x ⟨hx,fun i => ?_⟩
  have hF := homogeneous (hP i) (hs i)
  rw [eval_initialForm (hP i) (hs i) hb, he, hF.eval_rescale,
    show eval y (complete (d i) (f i)) = 0 from hy i, mul_zero]

/-- A failure of equality is equivalent to a nonempty boundary intersection. -/
theorem strict_iff_boundary [IsAlgClosed K]
    (hP : ∀ i, (P i).body = (d i : ℝ) • unitSimplex ι)
    (hs : ∀ i, f i ∈ MixedVolume.slice K (P i).body)
    (hb : IsolatedBoundary (completion d f))
    (Z : Finset (ι → K)) (ht : ∀ x, x ∈ Z ↔ TorusZero f x)
    (hi : ∀ x ∈ Z, IsIsolatedZero f x) :
    ((∑ x ∈ Z, multiplicity f x : ℕ) : ℝ) + 1 ≤ mixedVolume (fun i => (P i).body) ↔
      ∃ y, (∃ j, y j = 0) ∧ (∃ j, y j ≠ 0) ∧ ∀ i, eval y (completion d f i) = 0 := by
  rw [← bad_iff_boundary hP hs]
  refine ⟨fun hle hc => ?_,fun h => simplex_deficit hP hs hb h Z (fun x hx => (ht x).mp hx) hi⟩
  have he := bernsteinEquality P f hs hc Z ht
  linarith only [he, hle]

end Facet

end AlgebraicLifting.Projective
