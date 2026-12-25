import AlgebraicLifting.Intersection.SeriesRegular
import AlgebraicLifting.MixedVolume.LocalInterpolation

/-! # Specialization of relations on the generic fiber -/
noncomputable section
namespace AlgebraicLifting.Intersection
open MvPolynomial Finset MixedVolume
open scoped nonZeroDivisors

variable {ι K : Type} [Field K]

abbrev GenericField (K : Type) [Field K] := FractionRing (PowerSeries K)

def extendSeries (K : Type) [Field K] : PowerSeries K →+* GenericField K :=
  algebraMap _ _

def extendConstants (K : Type) [Field K] : K →+* GenericField K :=
  (extendSeries K).comp PowerSeries.C

/-- Form the local power series ring only after fixing the closed point. -/
def atPoint (x : ι → K) :
    MvPolynomial ι (PowerSeries K) →+* PowerSeries (pointRing x) :=
  eval₂Hom (PowerSeries.map (algebraMap K (pointRing x)))
    (fun i => PowerSeries.C (algebraMap (MvPolynomial ι K) (pointRing x) (X i)))

theorem specialize_atPoint (x : ι → K) (p : MvPolynomial ι (PowerSeries K)) :
    PowerSeries.constantCoeff (atPoint x p) =
      algebraMap _ (pointRing x) (MvPolynomial.map PowerSeries.constantCoeff p) := by
  let φ := algebraMap (MvPolynomial ι K) (pointRing x)
  have he : PowerSeries.constantCoeff.comp (atPoint x) =
      φ.comp (MvPolynomial.map PowerSeries.constantCoeff) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, atPoint, eval₂Hom_C, RingHom.comp_apply, map_C]
      change algebraMap K (pointRing x) (PowerSeries.constantCoeff a) = _
      rw [IsScalarTower.algebraMap_apply K (MvPolynomial ι K) (pointRing x)]
      rfl
    · intro i
      simp [atPoint, φ]
  exact DFunLike.congr_fun he p

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- Clearing just one polynomial relation uses only a scalar denominator. -/
theorem clear_relation (I : Ideal (MvPolynomial ι (PowerSeries K)))
    (a : MvPolynomial ι (PowerSeries K))
    (h : MvPolynomial.map (extendSeries K) a ∈ I.map (MvPolynomial.map (extendSeries K))) :
    ∃ d : PowerSeries K, d ≠ 0 ∧ C d * a ∈ I := by
  rw [extendSeries, ← MvPolynomial.algebraMap_def,
    IsLocalization.algebraMap_mem_map_algebraMap_iff ((PowerSeries K)⁰.map C)] at h
  obtain ⟨_, ⟨d, hd, rfl⟩, ha⟩ := h
  exact ⟨d, nonZeroDivisors.ne_zero hd, ha⟩

theorem cancel_denominator {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsNoetherianRing R] (φ : K →+* R) (l : List (PowerSeries R))
    (h : RingTheory.Sequence.IsRegular R (l.map PowerSeries.constantCoeff))
    {a : PowerSeries R} {d : PowerSeries K} (hd : d ≠ 0)
    (ha : PowerSeries.map φ d * a ∈ Ideal.ofList l) : a ∈ Ideal.ofList l := by
  have hu := (PowerSeries.isUnit_divided_by_X_pow_order hd).map (PowerSeries.map φ)
  apply series_cancel l h (n := d.order.toNat)
  apply ((Ideal.ofList l).unit_mul_mem_iff_mem hu).mp
  rw [← mul_assoc, mul_comm _ (PowerSeries.X ^ _), ← PowerSeries.map_X φ,
    ← map_pow, ← map_mul, PowerSeries.X_pow_order_mul_divXPowOrder]
  exact ha

variable [Fintype ι]

def rowIdeal {R : Type} [CommRing R] (F : ι → MvPolynomial ι R) :=
  Ideal.ofList ((univ : Finset ι).toList.map F)

theorem rowIdeal_eq {R : Type} [CommRing R] (F : ι → MvPolynomial ι R) :
    rowIdeal F = Ideal.span (Set.range F) := by
  apply congrArg Ideal.span
  ext p
  simp [Set.mem_range]

theorem specialize_relation (f : ι → MvPolynomial ι K) {x : ι → K}
    (hx : IsIsolatedZero f x) (F : ι → MvPolynomial ι (PowerSeries K))
    (hf : ∀ i, MvPolynomial.map PowerSeries.constantCoeff (F i) = f i)
    (a : MvPolynomial ι (PowerSeries K))
    (ha : MvPolynomial.map (extendSeries K) a ∈
      (rowIdeal F).map (MvPolynomial.map (extendSeries K))) :
    algebraMap _ (pointRing x) (MvPolynomial.map PowerSeries.constantCoeff a) ∈
      equationIdeal f x := by
  let l := (univ : Finset ι).toList
  let v := (l.map F).map (atPoint x)
  have he : v.map PowerSeries.constantCoeff =
      l.map (fun i => algebraMap _ (pointRing x) (f i)) := by
    simp [v, Function.comp_def, specialize_atPoint, hf]
  have hr : RingTheory.Sequence.IsRegular (pointRing x) (v.map PowerSeries.constantCoeff) :=
    he.symm ▸ hx.regular
  obtain ⟨d, hd, hm⟩ := clear_relation _ _ ha
  have h := Ideal.mem_map_of_mem (atPoint x) hm
  rw [map_mul, rowIdeal, Ideal.map_ofList] at h
  rw [show atPoint x (C d) = PowerSeries.map (algebraMap K (pointRing x)) d from
    eval₂Hom_C _ _ _] at h
  have hm' : atPoint x a ∈ Ideal.ofList v :=
    cancel_denominator (algebraMap K (pointRing x)) v hr hd h
  have hh := Ideal.mem_map_of_mem PowerSeries.constantCoeff hm'
  rw [specialize_atPoint, Ideal.map_ofList, he] at hh
  rw [equationIdeal_eq]
  exact hh

end AlgebraicLifting.Intersection
