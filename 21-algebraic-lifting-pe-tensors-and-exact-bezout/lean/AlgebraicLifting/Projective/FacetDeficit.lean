import AlgebraicLifting.Projective.FacetCount
import AlgebraicLifting.Projective.Jacobian

/-! # Strict deficits and a converse to Bernstein equality for simplex systems -/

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
variable [DecidableEq ι] {f : ι → MvPolynomial ι K}
  {P : ι → MixedVolume.Poly ι} {d : ι → ℕ}

/-- A chart is only required near each individual boundary solution. -/
def IsolatedBoundary (F : ι → MvPolynomial (Unit ⊕ ι) K) : Prop :=
  ∀ y, (∃ j, y j = 0) → (∃ j, y j ≠ 0) → (∀ i, eval y (F i) = 0) →
    ∃ a, IsIsolatedIn (label ι) F y a

theorem boundary_deficit (hP : ∀ i, (P i).body = (d i : ℝ) • unitSimplex ι)
    (hs : ∀ i, f i ∈ MixedVolume.slice K (P i).body)
    (Z : Finset (ι → K)) (ht : ∀ x ∈ Z, ∀ j, x j ≠ 0)
    (hi : ∀ x ∈ Z, IsIsolatedZero f x)
    {y a : Unit ⊕ ι → K} (hz : ∃ j, y j = 0)
    (hy : IsIsolatedIn (label ι) (completion d f) y a) :
    ((∑ x ∈ Z, multiplicity f x : ℕ) : ℝ) + 1 ≤ mixedVolume (fun i => (P i).body) := by
  have hF (i) := homogeneous (hP i) (hs i)
  let z : IsolatedRepresentative (label ι) (completion d f) := ⟨(y,a),hy⟩
  let u := Quotient.mk (pointRelation (label ι) (completion d f)) z
  have hpos : 1 ≤ projMultiplicity (label ι) (completion d f) y a :=
    pointLength_pos (d := fun i _ => d i) hF u
  apply le_trans _ (boundary_count hP hs Z ht hi hz hy)
  exact add_le_add le_rfl (by exact_mod_cast hpos)

/-- Any bad weight gives a projective boundary solution, including weights
with ties and weights for which some initial polynomials vanish identically. -/
theorem bad_boundary (hP : ∀ i, (P i).body = (d i : ℝ) • unitSimplex ι)
    (hs : ∀ i, f i ∈ MixedVolume.slice K (P i).body)
    (hbad : ¬ BernsteinCondition P f) :
    ∃ y, (∃ j, y j = 0) ∧ (∃ j, y j ≠ 0) ∧ ∀ i, eval y (completion d f i) = 0 := by
  unfold BernsteinCondition at hbad
  push Not at hbad
  obtain ⟨w,hw,x,hx⟩ := hbad
  obtain ⟨b,hb⟩ := minimum_exists w
  refine ⟨boundary w b x, boundary_has_zero hw b x, boundary_nonzero hb hx.1, fun i => ?_⟩
  exact (eval_initialForm (hP i) (hs i) hb x).symm.trans (hx.2 i)

theorem simplex_deficit (hP : ∀ i, (P i).body = (d i : ℝ) • unitSimplex ι)
    (hs : ∀ i, f i ∈ MixedVolume.slice K (P i).body)
    (hb : IsolatedBoundary (completion d f)) (hbad : ¬ BernsteinCondition P f)
    (Z : Finset (ι → K)) (ht : ∀ x ∈ Z, TorusZero f x)
    (hi : ∀ x ∈ Z, IsIsolatedZero f x) :
    ((∑ x ∈ Z, multiplicity f x : ℕ) : ℝ) + 1 ≤ mixedVolume (fun i => (P i).body) := by
  obtain ⟨y,hz,hn,hf⟩ := bad_boundary hP hs hbad
  obtain ⟨a,ha⟩ := hb y hz hn hf
  exact boundary_deficit hP hs Z (fun x hx => (ht x hx).1) hi hz ha

/-- Necessity and sufficiency in every dimension when the completed
boundary has only isolated rational intersections. -/
theorem simplex_exact_iff [IsAlgClosed K]
    (hP : ∀ i, (P i).body = (d i : ℝ) • unitSimplex ι)
    (hs : ∀ i, f i ∈ MixedVolume.slice K (P i).body)
    (hb : IsolatedBoundary (completion d f))
    (Z : Finset (ι → K)) (ht : ∀ x, x ∈ Z ↔ TorusZero f x)
    (hi : ∀ x ∈ Z, IsIsolatedZero f x) :
    ((∑ x ∈ Z, multiplicity f x : ℕ) : ℝ) = mixedVolume (fun i => (P i).body) ↔
      BernsteinCondition P f := by
  refine ⟨fun e => ?_,fun hc => bernsteinEquality P f hs hc Z ht⟩
  by_contra h
  have hle := simplex_deficit hP hs hb h Z (fun x hx => (ht x).mp hx) hi
  linarith only [e,hle]

/-- A concrete criterion in the chart dividing by the coordinate indexed by j. -/
def InvertibleChart (F : ι → MvPolynomial (Unit ⊕ ι) K) (y : Unit ⊕ ι → K)
    (j : Unit ⊕ ι) : Prop :=
  (Matrix.of fun i k => eval (affineCoordinates (label ι) (fun _ => j) y)
    (pderiv k (affineRows (label ι) (fun _ => j) F i))).det ≠ 0

theorem isolated_of_chart_jacobian
    {F : ι → MvPolynomial (Unit ⊕ ι) K}
    (hF : ∀ i, BlockHomogeneous (Sum.elim id (label ι)) (fun _ => d i) (F i))
    {y : Unit ⊕ ι → K} (hy : ∀ i, eval y (F i) = 0) {j : Unit ⊕ ι} (hj : y j ≠ 0)
    (hJ : InvertibleChart F y j) :
    IsIsolatedIn (label ι) F y (standardForm (Sum.elim id (label ι)) (fun _ => j)) := by
  let k := fun _ : Unit => j
  have hk (u) : Sum.elim id (label ι) (k u) = u := Subsingleton.elim _ _
  have hn (u) : y (k u) ≠ 0 := hj
  have hz (i) : eval (affineCoordinates (label ι) k y) (affineRows (label ι) k F i) = 0 := by
    rw [affineCoordinates, affineRows, eval_dehom hk (normal_coordinate hk hn)]
    rw [normalize, (hF i).eval_rescale, hy, mul_zero]
  have hi := Intersection.simple_isolated_multiplicity _ _ hz hJ
  exact ⟨(standard_open hk y).mpr hn,
    (dehom_isolated_iff hk (normal_coordinate hk hn) F).mpr hi.1⟩

end Facet

end AlgebraicLifting.Projective
