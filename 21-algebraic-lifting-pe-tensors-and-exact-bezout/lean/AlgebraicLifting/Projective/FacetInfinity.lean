import AlgebraicLifting.Projective.FacetConverse

/-! # The opposite facet and the three-dimensional deficit test -/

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


def infinityPoint (x : ι → K) : Unit ⊕ ι → K := Sum.elim (fun _ => 0) x

variable [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {f : ι → MvPolynomial ι K} {P : ι → MixedVolume.Poly ι} {d : ι → ℕ}

theorem infinity_zero_iff (hP : ∀ i, (P i).body = (d i : ℝ) • unitSimplex ι)
    (hs : ∀ i, f i ∈ MixedVolume.slice K (P i).body) (x : ι → K) :
    TorusZero (faceRows P f (fun _ => -1)) x ↔
      (∀ i, x i ≠ 0) ∧ ∀ i, eval (infinityPoint x) (completion d f i) = 0 := by
  unfold TorusZero faceRows completion infinityPoint
  simp_rw [fun i => eval_at_infinity (hP i) (hs i)]

/-- Only one isolated point is required. Other boundary components may
have positive dimension, and the counted affine set need not be exhaustive. -/
theorem infinity_deficit (hP : ∀ i, (P i).body = (d i : ℝ) • unitSimplex ι)
    (hs : ∀ i, f i ∈ MixedVolume.slice K (P i).body)
    {x : ι → K} (hx : TorusZero (faceRows P f (fun _ => -1)) x)
    {j : ι} (hJ : InvertibleChart (completion d f) (infinityPoint x) (.inr j))
    (Z : Finset (ι → K)) (ht : ∀ z ∈ Z, TorusZero f z)
    (hi : ∀ z ∈ Z, IsIsolatedZero f z) :
    ((∑ z ∈ Z, multiplicity f z : ℕ) : ℝ) + 1 ≤ mixedVolume (fun i => (P i).body) := by
  have hz := ((infinity_zero_iff hP hs x).mp hx).2
  have hu : infinityPoint x (.inr j) ≠ 0 := hx.1 j
  have hp := isolated_of_chart_jacobian (d := d) (fun i => homogeneous (hP i) (hs i))
    hz hu hJ
  exact boundary_deficit hP hs Z (fun z h => (ht z h).1) hi ⟨.inl (),rfl⟩ hp

/-- If all other face systems are nonvanishing on the torus, a single
primitive normal tests the full Bernstein condition. -/
theorem opposite_test (hP : ∀ i, (P i).body = (d i : ℝ) • unitSimplex ι)
    (hs : ∀ i, f i ∈ MixedVolume.slice K (P i).body)
    (ho : ∀ w : ι → ℤ, w ≠ 0 → (¬ ∃ b < 0, w = fun _ => b) →
      ∀ x, ¬ TorusZero (faceRows P f w) x) :
    BernsteinCondition P f ↔ ∀ x, ¬ TorusZero (faceRows P f (fun _ => -1)) x := by
  constructor
  · intro h
    apply h
    intro he
    have he' := congrFun he (Classical.arbitrary ι)
    norm_num at he'
  intro h w hw x hx
  by_cases hw' : ∃ b < 0, w = fun _ => b
  · obtain ⟨b,hb,rfl⟩ := hw'
    have hm : IsMinimum (fun _ : ι => b) b := by
      refine ⟨?_,.inr (Classical.arbitrary ι),rfl⟩
      rintro (j|i)
      · exact hb.le
      exact le_rfl
    have he : boundary (fun _ : ι => b) b x = infinityPoint x := by
      funext j
      cases j
      · simp [boundary,weight,infinityPoint,ne_of_gt hb]
      simp [boundary,weight,infinityPoint,affinePoint]
    apply h x
    apply (infinity_zero_iff hP hs x).mpr
    refine ⟨hx.1, fun i => ?_⟩
    rw [← he, completion, ← eval_initialForm (hP i) (hs i) hm]
    exact hx.2 i
  exact ho w hw hw' x hx

/-- In dimension three the plane at infinity gives a two-dimensional
face. The affine Jacobian test is applied after choosing a nonzero chart
coordinate on that plane. -/
theorem three_facet_exact_iff [IsAlgClosed K]
    {F : Fin 3 → MvPolynomial (Fin 3) K} {Q : Fin 3 → MixedVolume.Poly (Fin 3)}
    {D : Fin 3 → ℕ}
    (hQ : ∀ i, (Q i).body = (D i : ℝ) • unitSimplex (Fin 3))
    (hs : ∀ i, F i ∈ MixedVolume.slice K (Q i).body)
    (ho : ∀ w : Fin 3 → ℤ, w ≠ 0 → (¬ ∃ b < 0, w = fun _ => b) →
      ∀ x, ¬ TorusZero (faceRows Q F w) x)
    (hJ : ∀ x, TorusZero (faceRows Q F (fun _ => -1)) x →
      ∃ j, InvertibleChart (completion D F) (infinityPoint x) (.inr j))
    (Z : Finset (Fin 3 → K)) (hz : ∀ z, z ∈ Z ↔ TorusZero F z)
    (hi : ∀ z ∈ Z, IsIsolatedZero F z) :
    ((∑ z ∈ Z, multiplicity F z : ℕ) : ℝ) = mixedVolume (fun i => (Q i).body) ↔
      ∀ x, ¬ TorusZero (faceRows Q F (fun _ => -1)) x := by
  constructor
  · intro e x hx
    obtain ⟨j,hj⟩ := hJ x hx
    have hle := infinity_deficit hQ hs hx hj Z (fun z h => (hz z).mp h) hi
    linarith only [e, hle]
  intro h
  exact bernsteinEquality Q F hs ((opposite_test hQ hs ho).mpr h) Z hz

end Facet

end AlgebraicLifting.Projective
