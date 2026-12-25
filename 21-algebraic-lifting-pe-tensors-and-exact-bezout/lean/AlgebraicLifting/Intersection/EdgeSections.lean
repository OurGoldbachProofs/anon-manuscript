import AlgebraicLifting.Intersection.PickArea

/-! # A planar Brunn–Minkowski proof by comparing chord lengths

The set `layers P H` is the vertically compressed region of all chords
in `P`. Its section at height `t` records the abscissae supporting a
chord of length at least `t H`. Its area is the area of `P` divided by
`H`. The construction only needs compactness and convexity. -/

noncomputable section
namespace AlgebraicLifting.Intersection.Edge
open scoped Pointwise
open Set MeasureTheory

namespace Sections
variable {P Q : Set (ℝ × ℝ)} {H K x y t : ℝ}

def vertical (P : Set (ℝ × ℝ)) (x : ℝ) := {y | (x,y) ∈ P}
def horizontal (P : Set (ℝ × ℝ)) (y : ℝ) := {x | (x,y) ∈ P}

theorem compact_horizontal (h : IsCompact P) (y : ℝ) : IsCompact (horizontal P y) := by
  have he : horizontal P y = Prod.fst '' (P ∩ Prod.snd ⁻¹' {y}) := by
    ext x
    constructor
    · exact fun hx => ⟨(x,y),⟨hx,rfl⟩,rfl⟩
    · rintro ⟨⟨u,v⟩,⟨hu,rfl : v = y⟩,rfl⟩
      exact hu
  rw [he]
  exact (h.inter_right (isClosed_singleton.preimage continuous_snd)).image continuous_fst

theorem indicator_integrable (h : IsCompact P) :
    Integrable (P.indicator (1 : ℝ × ℝ → ℝ)) ((volume : Measure ℝ).prod volume) := by
  rw [integrable_indicator_iff h.measurableSet, ← Measure.volume_eq_prod]
  exact integrableOn_const (C := (1 : ℝ)) h.measure_ne_top

theorem area_vertical (h : IsCompact P) :
    volume.real P = ∫ x, volume.real (vertical P x) := by
  rw [Measure.volume_eq_prod, ← integral_indicator_one h.measurableSet,
    integral_prod _ (indicator_integrable h)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  have he : (fun y => P.indicator (1 : ℝ × ℝ → ℝ) (x,y)) =
      (vertical P x).indicator 1 := by
    ext y
    by_cases hm : (x,y) ∈ P <;> simp [indicator, vertical, hm]
  change (∫ y, (fun z => P.indicator (1 : ℝ × ℝ → ℝ) (x,z)) y) = _
  rw [he]
  exact integral_indicator_one (Pick.compact_fiber h x).measurableSet

theorem area_horizontal (h : IsCompact P) :
    volume.real P = ∫ y, volume.real (horizontal P y) := by
  rw [Measure.volume_eq_prod, ← integral_indicator_one h.measurableSet,
    integral_prod_symm _ (indicator_integrable h)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  have he : (fun x => P.indicator (1 : ℝ × ℝ → ℝ) (x,y)) =
      (horizontal P y).indicator 1 := by
    ext x
    by_cases hm : (x,y) ∈ P <;> simp [indicator, horizontal, hm]
  change (∫ x, (fun z => P.indicator (1 : ℝ × ℝ → ℝ) (z,y)) x) = _
  rw [he, integral_indicator_one (compact_horizontal h y).measurableSet]

theorem integrable_horizontal (h : IsCompact P) :
    Integrable (fun y => volume.real (horizontal P y)) := by
  refine (indicator_integrable h).integral_prod_right.congr ?_
  refine Filter.Eventually.of_forall fun y => ?_
  have he : (fun x => P.indicator (1 : ℝ × ℝ → ℝ) (x,y)) =
      (horizontal P y).indicator 1 := by
    ext x
    by_cases hm : (x,y) ∈ P <;> simp [indicator, horizontal, hm]
  change (∫ x, (fun z => P.indicator (1 : ℝ × ℝ → ℝ) (z,y)) x) = _
  rw [he, integral_indicator_one (compact_horizontal h y).measurableSet]

def chords (P : Set (ℝ × ℝ)) : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (P ×ˢ P) ∩ {p | p.1.1 = p.2.1 ∧ p.1.2 ≤ p.2.2}

theorem compact_chords (h : IsCompact P) : IsCompact (chords P) :=
  (h.prod h).inter_right
    ((isClosed_eq continuous_fst.fst continuous_snd.fst).inter
      (isClosed_le continuous_fst.snd continuous_snd.snd))

def layers (P : Set (ℝ × ℝ)) (H : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.2 ∧ ∃ y, (p.1,y) ∈ P ∧ (p.1,y+p.2*H) ∈ P}

theorem compact_layers (h : IsCompact P) (hH : 0 < H) : IsCompact (layers P H) := by
  have he : layers P H =
      (fun p => (p.1.1,(p.2.2-p.1.2)/H)) '' chords P := by
    ext ⟨x,t⟩
    constructor
    · rintro ⟨ht,y,hy,hy'⟩
      exact ⟨((x,y),(x,y+t*H)),⟨⟨hy,hy'⟩,rfl,le_add_of_nonneg_right
        (mul_nonneg ht hH.le)⟩,by simp [hH.ne']⟩
    · rintro ⟨⟨⟨u,v⟩,⟨w,z⟩⟩,⟨⟨hu,hw⟩,huv,hv⟩,he⟩
      change u = w at huv
      subst w
      change (u,(z-v)/H) = (x,t) at he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      refine ⟨div_nonneg (sub_nonneg.mpr hv) hH.le,v,hu,?_⟩
      change (u,v+(z-v)/H*H) ∈ P
      rw [div_mul_cancel₀ _ hH.ne', add_sub_cancel]; exact hw
  rw [he]
  exact (compact_chords h).image (by fun_prop)

theorem vertical_layers (h : IsCompact P) (c : Convex ℝ P) (hH : 0 < H) (x : ℝ) :
    volume.real (vertical (layers P H) x) = volume.real (vertical P x) / H := by
  by_cases hx : x ∈ Prod.fst '' P
  · let a := -Pick.upper (Pick.mirror '' P) x
    let b := Pick.upper P x
    have hab : a ≤ b := Pick.lower_le h (Pick.upper_mem h hx)
    have he : vertical P x = Icc a b := Pick.fiber_eq h c hx
    have hf : vertical (layers P H) x = Icc 0 ((b-a)/H) := by
      ext t
      have hi (y : ℝ) : (x,y) ∈ P ↔ a ≤ y ∧ y ≤ b := Set.ext_iff.mp he y
      change (0 ≤ t ∧ ∃ y, (x,y) ∈ P ∧ (x,y+t*H) ∈ P) ↔ 0 ≤ t ∧ t ≤ (b-a)/H
      simp only [hi, le_div_iff₀ hH]
      constructor
      · rintro ⟨ht,y,⟨hy,_⟩,_,hy'⟩
        exact ⟨ht,by linarith⟩
      · rintro ⟨ht,ht'⟩
        exact ⟨ht,a,⟨le_rfl,hab⟩,le_add_of_nonneg_right (mul_nonneg ht hH.le),by linarith⟩
    rw [hf, he, Real.volume_real_Icc_of_le hab,
      Real.volume_real_Icc_of_le (div_nonneg (sub_nonneg.mpr hab) hH.le), sub_zero]
  have he : vertical P x = ∅ := eq_empty_of_forall_notMem
    fun y hy => hx ⟨(x,y),hy,rfl⟩
  have hf : vertical (layers P H) x = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro _ ⟨_,y,hy,_⟩
    exact hx ⟨(x,y),hy,rfl⟩
  rw [he,hf,measureReal_empty,zero_div]

theorem area_layers (h : IsCompact P) (c : Convex ℝ P) (hH : 0 < H) :
    volume.real (layers P H) = volume.real P / H := by
  rw [area_vertical (compact_layers h hH), area_vertical h]
  simp_rw [vertical_layers h c hH, integral_div]

end Sections
end AlgebraicLifting.Intersection.Edge
