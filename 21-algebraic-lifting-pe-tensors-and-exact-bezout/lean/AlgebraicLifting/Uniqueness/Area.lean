import AlgebraicLifting.Uniqueness.Layers

/-! Comparison with facet measures without a common normal fan. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Uniqueness
open MeasureTheory Filter Topology Finset MixedVolume AlgebraicLifting.Convex LogConcave
open scoped Pointwise
namespace Supports
variable {n : ℕ} {ρ : Type} {L : ρ → (Fin (n+1) → ℝ) →ₗ[ℝ] ℝ}
variable {e : ρ → FacetCoordinates n} {h k : ρ → ℝ} {u : ρ → Fin n → ℝ}
variable {t δ a : ℝ}
variable [Fintype ρ]

def mass (L : ρ → (Fin (n+1) → ℝ) →ₗ[ℝ] ℝ) (e : ρ → FacetCoordinates n)
    (h k : ρ → ℝ) := ∑ i, k i * (facetFactor (e i) * volume.real (base L e h i))

def layers (L : ρ → (Fin (n+1) → ℝ) →ₗ[ℝ] ℝ) (e : ρ → FacetCoordinates n)
    (h k : ρ → ℝ) (u : ρ → Fin n → ℝ) (t a b : ℝ) (i : ρ) :=
  prism (e i) (h i) (t*k i) (shiftedScale (base L e h i) (u i) a b)

theorem layers_measure (he : adapted L e) (p : Presentation L h)
    (hk : ∀ i, 0 < k i) (u : ρ → Fin n → ℝ) (ht : 0 < t) (ha : 0 ≤ a) (b : ℝ) :
    (∀ i, MeasurableSet (layers L e h k u t a b i)) ∧
    (∀ i, volume (layers L e h k u t a b i) ≠ ⊤) ∧
    ∑ i, volume.real (layers L e h k u t a b i) = t * (a^n * mass L e h k) := by
  have hc (i) := shiftedScale_compact (compact_base he p i) (u i) a b
  have hp (i) := prism_volume (e i) (h i) (mul_pos ht (hk i)).le (hc i)
  refine ⟨fun i => ?_,fun i => (hp i).2,?_⟩
  · exact (measurableSet_Ioc.prod (hc i).measurableSet).preimage
      (e i).symm.toLinearMap.continuous_of_finiteDimensional.measurable
  rw [mass,mul_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [layers,(hp i).1,shiftedScale_volume _ _ ha]
  ring

theorem upper (he : adapted L e) (p : Presentation L h) (q : Presentation L k)
    (hk : ∀ i, 0 < k i) :
    variation (region L h) (region L k) ≤ mass L e h k := by
  obtain ⟨u,d,hd,hm⟩ := margin he p k
  have hu : Tendsto (fun t : ℝ => (1+t/d)^n * mass L e h k) (𝓝[>] 0) (𝓝 (mass L e h k)) := by
    have hc : Continuous (fun t : ℝ => (1+t/d)^n * mass L e h k) := by fun_prop
    simpa using (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  refine le_of_tendsto_of_tendsto (first_variation p.body q.body) hu ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  let a := t/d
  have ha : 0 < a := div_pos ht' hd
  let f := layers L e h k u t (1+a) (-a)
  obtain ⟨_,hf,heq⟩ := layers_measure he p hk u ht' (show 0 ≤ 1+a by positivity) (-a)
  have hs : region L h ⊆ region L h + t • region L k := by
    intro x hx
    have hz : (0 : Fin (n+1) → ℝ) ∈ region L k := fun i => by rw [map_zero]; exact (hk i).le
    exact Set.mem_add.mpr ⟨x,hx,_,Set.mem_smul_set.mpr ⟨0,hz,rfl⟩,by rw [smul_zero,add_zero]⟩
  rw [div_le_iff₀ ht',mul_comm _ t,← measureReal_sdiff hs p.body.compact.measurableSet
    (p.body.add (q.body.smul t)).compact.measure_ne_top,← heq]
  exact (measureReal_mono (upper_layer he hk (fun s hs i j hij => (hm s hs i j hij).2)
    ht' ha (div_mul_cancel₀ _ hd.ne')) (ne_of_lt ((measure_iUnion_le f).trans_lt (by
      rw [tsum_fintype]
      exact ENNReal.sum_lt_top.mpr fun i _ => lt_top_iff_ne_top.mpr (hf i))))).trans
      (measureReal_iUnion_fintype_le f)

theorem lower (he : adapted L e) (p : Presentation L h) (hh : ∀ i, 0 < h i) :
    mass L e h h ≤ variation (region L h) (region L h) := by
  obtain ⟨u,d,hd,hm⟩ := margin he p h
  have hl : Tendsto (fun t : ℝ => (1-t/d)^n * mass L e h h) (𝓝[>] 0) (𝓝 (mass L e h h)) := by
    have hc : Continuous (fun t : ℝ => (1-t/d)^n * mass L e h h) := by fun_prop
    simpa using (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  refine le_of_tendsto_of_tendsto hl (first_variation p.body p.body) ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)] with t ht ht₁
  have ht' : 0 < t := ht
  let a := t/d
  have ha : 0 < a := div_pos ht' hd
  have ha' : a ≤ 1 := (div_le_one hd).mpr (le_of_lt ht₁)
  let f := layers L e h h u t (1-a) a
  obtain ⟨hf,hfin,heq⟩ := layers_measure he p hh u ht' (sub_nonneg.mpr ha') a
  have hb := lower_layer he hh (fun s hs i j hij => (hm s hs i j hij).1)
    ha ha' (div_mul_cancel₀ _ hd.ne')
  have hdj : Pairwise (Function.onFun Disjoint f) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => (hb i hi).1.1.not_ge ((hb j hj).2 i hij)
  have hs : region L h ⊆ region L h + t • region L h := by
    intro x hx
    have hz : (0 : Fin (n+1) → ℝ) ∈ region L h := fun i => by rw [map_zero]; exact (hh i).le
    exact Set.mem_add.mpr ⟨x,hx,_,Set.mem_smul_set.mpr ⟨0,hz,rfl⟩,by rw [smul_zero,add_zero]⟩
  have hfin' := (p.body.add (p.body.smul t)).compact.measure_ne_top (μ := volume)
  rw [le_div_iff₀ ht',mul_comm _ t,← measureReal_sdiff hs p.body.compact.measurableSet hfin',
    ← heq,← measureReal_iUnion_fintype hdj hf hfin]
  apply measureReal_mono _ (measure_ne_top_of_subset Set.sdiff_subset hfin')
  refine Set.iUnion_subset fun i x hx => ?_
  obtain ⟨hz,hother⟩ := hb i hx
  refine ⟨?_,fun hn => hz.1.not_ge (hn i)⟩
  have he' := p.body.convex.add_smul (show (0:ℝ) ≤ 1 by norm_num) ht'.le
  rw [one_smul] at he'
  rw [← he',Set.mem_smul_set_iff_inv_smul_mem₀ (by positivity)]
  intro j
  rw [map_smul,smul_eq_mul,inv_mul_le_iff₀ (by positivity : 0 < 1+t),add_mul,one_mul]
  by_cases hj : j = i
  · subst j; exact hz.2
  exact (hother j hj).trans (le_add_of_nonneg_right (mul_pos ht' (hh j)).le)

end Supports
end AlgebraicLifting.Uniqueness
