import AlgebraicLifting.Intersection.PickHull
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # The area between the upper and lower envelopes

Both envelopes are bounded measurable functions over the projection,
including when the hull is a point or a segment.
-/

noncomputable section
namespace AlgebraicLifting.Intersection.Pick
open MeasureTheory Set

variable {V : Finset (ℤ × ℤ)} {P : Set (ℝ × ℝ)} {a b x y : ℝ}

def mirror : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  (LinearMap.fst ℝ ℝ ℝ).prod (-LinearMap.snd ℝ ℝ ℝ)

theorem mirror_apply (z : ℝ × ℝ) : mirror z = (z.1, -z.2) := rfl

def flip (V : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) := V.image (fun z => (z.1,-z.2))

theorem hull_flip : latticeHull (flip V) = mirror '' latticeHull V := by
  rw [latticeHull, latticeHull, mirror.image_convexHull, flip, Finset.coe_image,
    image_image, image_image]
  simp only [embed, Int.cast_neg, mirror_apply]

theorem proj_mirror (P : Set (ℝ × ℝ)) : Prod.fst '' (mirror '' P) = Prod.fst '' P := by
  rw [image_image]
  rfl

theorem compact_mirror (hk : IsCompact P) : IsCompact (mirror '' P) :=
  hk.image mirror.continuous_of_finiteDimensional

theorem mem_mirror : (x,y) ∈ mirror '' P ↔ (x,-y) ∈ P := by
  constructor
  · rintro ⟨⟨a,b⟩,h,he⟩
    change (a,-b) = (x,y) at he
    cases he
    simpa
  · exact fun h => ⟨(x,-y),h,by simp [mirror_apply]⟩

theorem lower_mem (hk : IsCompact P) (hx : x ∈ Prod.fst '' P) :
    (x, -upper (mirror '' P) x) ∈ P :=
  mem_mirror.mp (upper_mem (compact_mirror hk) (by rwa [proj_mirror]))

theorem lower_le (hk : IsCompact P) (h : (x,y) ∈ P) : -upper (mirror '' P) x ≤ y :=
  neg_le.mp (le_upper (compact_mirror hk) (mem_mirror.mpr (by simpa using h : (x,- -y) ∈ P)))

theorem fiber_eq (hk : IsCompact P) (hc : Convex ℝ P) (hx : x ∈ Prod.fst '' P) :
    {y | (x,y) ∈ P} = Icc (-upper (mirror '' P) x) (upper P x) := by
  have hf : Convex ℝ {y | (x,y) ∈ P} := by
    intro u hu v hv s t hs ht hst
    have e : s*x+t*x = x := by rw [← add_mul, hst, one_mul]
    exact e ▸ fiber_mix hc (a := x) (b := x) (u := u) (v := v) hu hv hs ht hst
  exact Subset.antisymm (fun _ hy => ⟨lower_le hk hy,le_upper hk hy⟩)
    (hf.ordConnected.out (lower_mem hk hx) (upper_mem hk hx))

theorem measurable_upper (hk : IsCompact P) : Measurable (upper P) := by
  apply measurable_of_Ici
  intro k
  have e : upper P ⁻¹' Ici k = Prod.fst '' (P ∩ Prod.snd ⁻¹' Ici k) ∪
      ((Prod.fst '' P)ᶜ ∩ (fun _ : ℝ => sSup (∅ : Set ℝ)) ⁻¹' Ici k) := by
    ext t
    constructor
    · intro ht
      by_cases h : t ∈ Prod.fst '' P
      · exact Or.inl ⟨_, ⟨upper_mem hk h,ht⟩,rfl⟩
      · have he : {y | (t,y) ∈ P} = ∅ := eq_empty_of_forall_notMem
          (fun y hy => h ⟨(t,y),hy,rfl⟩)
        right
        refine ⟨h,?_⟩
        change k ≤ sSup (∅ : Set ℝ)
        rw [← he]
        exact ht
    · rintro (⟨⟨a,b⟩,⟨h,hu⟩,rfl⟩|⟨h,hu⟩)
      · exact le_trans (show k ≤ b from hu) (le_upper hk h)
      · have he : {y | (t,y) ∈ P} = ∅ := eq_empty_of_forall_notMem
          (fun y hy => h ⟨(t,y),hy,rfl⟩)
        change k ≤ sSup {y | (t,y) ∈ P}
        rw [he]
        exact hu
  rw [e]
  exact ((hk.inter_right (isClosed_Ici.preimage continuous_snd)).image
    continuous_fst).measurableSet.union
    ((hk.image continuous_fst).measurableSet.compl.inter (measurable_const measurableSet_Ici))

theorem integrable_upper (hk : IsCompact P) (hab : a ≤ b) (hp : Icc a b ⊆ Prod.fst '' P) :
    IntervalIntegrable (upper P) volume a b := by
  obtain ⟨C,hC⟩ := (hk.image continuous_snd.norm).bddAbove
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  exact IntegrableOn.of_bound isCompact_Icc.measure_lt_top
    (measurable_upper hk).aestronglyMeasurable C (ae_restrict_of_forall_mem measurableSet_Icc
      fun _ hx => hC (mem_image_of_mem _ (upper_mem hk (hp hx))))

theorem area_integral (hk : IsCompact P) (hc : Convex ℝ P) (hab : a ≤ b)
    (hp : Prod.fst '' P = Icc a b) :
    volume.real P = (∫ x in a..b, upper P x) + ∫ x in a..b, upper (mirror '' P) x := by
  have hm : Prod.fst '' (mirror '' P) = Icc a b := (proj_mirror P).trans hp
  rw [← intervalIntegral.integral_add (integrable_upper hk hab hp.ge)
    (integrable_upper (compact_mirror hk) hab hm.ge), intervalIntegral.integral_of_le hab,
    ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
  rw [Measure.volume_eq_prod, ← integral_indicator_one hk.measurableSet,
    integral_prod (P.indicator (1 : ℝ × ℝ → ℝ)) ((integrable_indicator_iff hk.measurableSet).mpr
      (integrableOn_const (C := (1 : ℝ)) (by rw [← Measure.volume_eq_prod]; exact hk.measure_ne_top)))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have ef : (fun y => P.indicator (1 : ℝ × ℝ → ℝ) (t,y)) =
      {y | (t,y) ∈ P}.indicator 1 := by
    ext y
    by_cases h : (t,y) ∈ P <;> simp [indicator, h]
  change (∫ y, (fun y => P.indicator (1 : ℝ × ℝ → ℝ) (t,y)) y) = _
  rw [ef, integral_indicator_one (compact_fiber hk t).measurableSet]
  by_cases ht : t ∈ Icc a b
  · have h := hp.ge ht
    rw [indicator_of_mem ht, fiber_eq hk hc h,
      Real.volume_real_Icc_of_le (le_upper hk (lower_mem hk h)), sub_neg_eq_add]
  · have he : {y | (t,y) ∈ P} = ∅ := eq_empty_of_forall_notMem
      (fun y hy => ht (hp.le ⟨(t,y),hy,rfl⟩))
    rw [he, measureReal_empty, indicator_of_notMem ht]

end AlgebraicLifting.Intersection.Pick
