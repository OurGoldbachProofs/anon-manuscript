import AlgebraicLifting.Intersection.FaceEscape
import AlgebraicLifting.MixedVolume.LocalSharp

/-! # Finiteness and isolation in arbitrary dimension

A positive-dimensional component in the torus would have a transcendental
coordinate. Keep that coordinate fixed under specialization, then examine a
pole of it. The resulting nonzero weight contradicts the facial condition. -/
noncomputable section
namespace AlgebraicLifting.Intersection
open MvPolynomial MixedVolume IntermediateField

variable {ι K : Type} [Fintype ι] [Field K] [IsAlgClosed K]
    {P : ι → MixedVolume.Poly ι} {f : ι → MvPolynomial ι K}

/-- A torus point, even over a transcendental extension, has only
algebraic coordinates. -/
theorem BernsteinCondition.algebraic (hc : BernsteinCondition P f)
    (hs : ∀ i, f i ∈ slice K (P i).body)
    {E : Type} [Field E] [Algebra K E] (x : ι → E)
    (hx : ∀ i, x i ≠ 0) (hz : ∀ i, aeval x (f i) = 0) (j : ι) :
    IsAlgebraic K (x j) := by
  by_contra ht
  obtain ⟨L,_,_,_,y,hy,he,ht',ha⟩ := specializeCurve f x hx hz j ht
  obtain ⟨A,π,w,_,hπ,hπ',hw,hval⟩ := curve_orders y hy j ht' ha
  apply hw
  exact hc.noEscape A hs f hs hπ hπ' w y hval
    (t := 0) (by rw [map_zero]; exact zero_lt_one) (by simp [he])

theorem BernsteinCondition.isolated (hc : BernsteinCondition P f)
    (hs : ∀ i, f i ∈ slice K (P i).body) {x : ι → K} (hx : TorusZero f x) :
    IsIsolatedZero f x := by
  refine isolated_of_generic f x hx.2 ?_
  intro E _ _ y hgen hz hspec
  have hy (i : ι) : y i ≠ 0 := by
    intro he
    exact hx.1 i (by simpa only [eval_X] using hspec (X i) ((aeval_X _ _).trans he))
  let T := adjoin K (Set.range y)
  have ht : Algebra.IsAlgebraic K T := by
    apply (isAlgebraic_adjoin_iff_isAlgebraic K E).mpr
    rintro _ ⟨j,rfl⟩
    exact hc.algebraic hs y hy hz j
  refine ⟨fun z => ?_⟩
  have hz' : z ∈ T := by rw [show T = ⊤ from hgen]; exact Set.mem_univ _
  exact (ht.isAlgebraic (⟨z,hz'⟩ : T)).algebraMap

theorem BernsteinCondition.finite (hc : BernsteinCondition P f)
    (hs : ∀ i, f i ∈ slice K (P i).body) : {x | TorusZero f x}.Finite := by
  refine Set.Finite.of_injOn (f := pointIdeal) ?_ point_injective.injOn
    (Ideal.finite_minimalPrimes_of_isNoetherianRing _ (Ideal.span (Set.range f)))
  exact fun x hx => (isolated_iff_minimalPrime _ _).mp (hc.isolated hs hx)

theorem bernsteinFiniteness (P : ι → MixedVolume.Poly ι) (f : ι → MvPolynomial ι K)
    (hs : ∀ i, f i ∈ slice K (P i).body) (hc : BernsteinCondition P f) :
    {x | TorusZero f x}.Finite ∧ ∀ x, TorusZero f x → IsIsolatedZero f x :=
  ⟨hc.finite hs, fun _ => hc.isolated hs⟩

end AlgebraicLifting.Intersection
