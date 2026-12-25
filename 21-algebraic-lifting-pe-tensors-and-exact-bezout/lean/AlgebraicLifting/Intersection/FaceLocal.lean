import AlgebraicLifting.MixedVolume.LocalInterpolation
import Mathlib.RingTheory.AdjoinRoot

/-! # Local length in one variable

The contraction of the local equation ideal is the power of the linear
factor at the chosen point. This argument also applies to inseparable rows. -/
noncomputable section
namespace AlgebraicLifting.Intersection
open MvPolynomial MixedVolume

variable {K : Type} [Field K]

abbrev lineEquiv (K : Type) [Field K] :=
  uniqueAlgEquiv K (Fin 1)

theorem line_eval (p : MvPolynomial (Fin 1) K) (x : Fin 1 → K) :
    (lineEquiv K p).eval (x 0) = eval x p :=
  eval₂_uniqueAlgEquiv (φ := RingHom.id K) (a := x)

theorem line_point (x : Fin 1 → K) :
    pointIdeal x =
      Ideal.span {(lineEquiv K).symm (Polynomial.X - Polynomial.C (x 0))} := by
  let e := lineEquiv K
  ext p
  rw [pointIdeal, RingHom.mem_ker, ← line_eval, Ideal.mem_span_singleton]
  change (e p).IsRoot (x 0) ↔ _
  rw [← Polynomial.dvd_iff_isRoot]
  constructor
  · intro h
    simpa only [AlgEquiv.symm_apply_apply] using map_dvd e.symm h
  · intro h
    simpa only [e, AlgEquiv.apply_symm_apply] using map_dvd e h

/-- An isolated rational root contributes its polynomial root multiplicity. -/
theorem line_multiplicity (p : MvPolynomial (Fin 1) K) (hp : p ≠ 0) (x : Fin 1 → K)
    (hx : eval x p = 0) :
    IsIsolatedZero (fun _ => p) x ∧
    multiplicity (fun _ => p) x = (lineEquiv K p).rootMultiplicity (x 0) := by
  let e := lineEquiv K
  let L := (e.symm (Polynomial.X - Polynomial.C (x 0)))
  let n := (e p).rootMultiplicity (x 0)
  let f : Fin 1 → MvPolynomial (Fin 1) K := fun _ => p
  have hp' : e p ≠ 0 := (map_ne_zero_iff e e.injective).mpr hp
  have hn : 0 < n := (Polynomial.rootMultiplicity_pos hp').mpr ((line_eval p x).trans hx)
  obtain ⟨q, he, hq⟩ := (e p).exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp' (x 0)
  have hf : p = L ^ n * e.symm q := by
    simpa only [map_mul, map_pow, AlgEquiv.symm_apply_apply] using congrArg e.symm he
  have hu : e.symm q ∉ pointIdeal x := by
    rw [pointIdeal, RingHom.mem_ker, ← line_eval]
    change ¬ (e (e.symm q)).IsRoot (x 0)
    rwa [AlgEquiv.apply_symm_apply, ← Polynomial.dvd_iff_isRoot]
  have hi : IsIsolatedZero f x := by
    refine ⟨fun _ => hx, fun P hP hle hsub => le_antisymm hsub ?_⟩
    rw [line_point, Ideal.span_singleton_le_iff_mem]
    have hm : L ^ n * e.symm q ∈ P := hf ▸ (show p ∈ P from hle 0)
    exact hP.mem_of_pow_mem n ((hP.mem_or_mem hm).resolve_right fun h => hu (hsub h))
  refine ⟨hi, ?_⟩
  let I := Ideal.span {L ^ n}
  have hi' : I.radical = pointIdeal x := by
    rw [show I = Ideal.span {L} ^ n from (Ideal.span_singleton_pow _ _).symm,
      Ideal.radical_pow _ hn.ne', ← line_point, (pointIdeal_prime x).radical]
  have heq : equationIdeal f x = I.map (algebraMap _ (pointRing x)) := by
    have hunit : IsUnit (algebraMap _ (pointRing x) (e.symm q)) :=
      IsLocalization.map_units (pointRing x) (⟨_,hu⟩ : (pointIdeal x).primeCompl)
    unfold equationIdeal f I
    rw [Set.range_const, Ideal.map_span, Ideal.map_span, Set.image_singleton,
      Set.image_singleton,hf,map_mul,Ideal.span_singleton_mul_right_unit hunit]
  have hker : RingHom.ker (localReduction f x) = I := by
    have hprim := Ideal.isPrimary_of_isMaximal_radical (show I.radical.IsMaximal
      by rw [hi']; exact point_maximal x)
    have hdis : Disjoint ((pointIdeal x).primeCompl : Set (MvPolynomial (Fin 1) K)) ↑I :=
      Set.disjoint_left.mpr fun _ ha hb => ha (hi'.le (Ideal.le_radical hb))
    apply Eq.trans (b := (equationIdeal f x).under (MvPolynomial (Fin 1) K))
    · exact Ideal.ext fun _ => localReduction_zero _ _ _
    rw [heq]
    exact IsLocalization.under_map_of_isPrimary_disjoint (pointIdeal x).primeCompl _ hprim hdis
  let J := Ideal.span {(Polynomial.X - Polynomial.C (x 0)) ^ n}
  have hJ : J = Ideal.map (e : MvPolynomial (Fin 1) K →+* Polynomial K)
      (RingHom.ker (localReduction f x)) := by
    rw [hker]
    unfold J I L
    rw [Ideal.map_span, Set.image_singleton]
    change _ = Ideal.span {e (e.symm (Polynomial.X - Polynomial.C (x 0)) ^ n)}
    rw [map_pow, AlgEquiv.apply_symm_apply]
  let E := (Ideal.quotientKerAlgEquivOfSurjective hi.reduction_surjective).symm.trans
    (Ideal.quotientEquivAlg _ J e hJ)
  exact E.toLinearEquiv.finrank_eq.trans
    (finrank_quotient_span_eq_natDegree.trans (by simp [Polynomial.natDegree_pow, n, e]))

end AlgebraicLifting.Intersection
