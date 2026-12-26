import AlgebraicLifting.MinkowskiExist.Existence

/-! Every supporting unit vector whose section has positive area occurs in the prescribed list. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MinkowskiExist
open MeasureTheory Filter Topology Finset MixedVolume AlgebraicLifting.Convex LogConcave
open scoped Pointwise
open Fan Uniqueness Supports
variable {n : ℕ} {ρ : Type} [Fintype ρ] {u : ρ → V n} {a h k : ρ → ℝ}

theorem interior_maximum {P : Set (V n)} {x : V n} (hx : x ∈ interior P)
    (L : U n) (hm : ∀ y ∈ P, L y ≤ L x) : L = 0 := by
  by_contra hn
  obtain ⟨w,hw⟩ := LinearMap.surjective_iff_ne_zero.mpr hn 1
  have hc : Tendsto (fun t : ℝ => x + t • w) (𝓝[>] 0) (𝓝 x) := by
    simpa using ((show Continuous (fun t : ℝ => x + t • w) by fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨t,ht,ht'⟩ := ((hc.eventually (mem_interior_iff_mem_nhds.mp hx)).and
    self_mem_nhdsWithin).exists
  have hi := hm _ ht
  rw [map_add,map_smul,hw,smul_eq_mul,mul_one] at hi
  exact (lt_add_of_pos_right _ ht').not_ge hi

theorem active_row {w : V n} {c : ℝ} (hw : dot w w = 1)
    (hs : ∀ x ∈ region (normals u) h, dot w x ≤ c)
    {x : V n} (hx : x ∈ region (normals u) h) (he : dot w x = c) :
    ∃ i, normals u i x = h i := by
  by_contra! H
  have hi : x ∈ interior (region (normals u) h) := by
    rw [mem_interior_iff_mem_nhds]
    change ∀ᶠ y in 𝓝 x, ∀ i, normals u i y ≤ h i
    refine eventually_all.mpr fun i => ?_
    filter_upwards [(normals u i).continuous_of_finiteDimensional.continuousAt.eventually
      (gt_mem_nhds (lt_of_le_of_ne (hx i) (H i)))] with _ h'
    exact le_of_lt h'
  rw [interior_maximum hi (dot w) (fun y hy => (hs y hy).trans_eq he.symm),LinearMap.zero_apply] at hw
  exact zero_ne_one hw

theorem Data.all_normals (p : Data u a) (hh : ∀ i, 0 < h i) (hr : Realizes u a h)
    (w : V n) (c : ℝ) :
    (dot w w = 1 ∧ (∀ x ∈ region (normals u) h, dot w x ≤ c) ∧
      0 < facetArea (region (normals u) h) w c) ↔
    ∃ i, w = u i ∧ c = h i ∧ facetArea (region (normals u) h) w c = a i := by
  constructor
  · rintro ⟨hw,hs,ha⟩
    let P := region (normals u) h
    let Q := (P ∩ {x | dot w x = c}) + (fun t : ℝ => t • w) '' Set.Ioc 0 1
    have hq : Convex ℝ Q :=
      ((region_convex _ _).inter (convex_hyperplane (dot w).isLinear c)).add
        ((convex_Ioc ..).linear_image (LinearMap.toSpanSingleton ℝ _ w))
    have hi : (interior Q).Nonempty := by
      by_contra hn
      have h₀ : volume Q = 0 :=
        measure_mono_null (show Q ⊆ frontier Q from fun x hx => ⟨subset_closure hx,fun e => hn ⟨x,e⟩⟩)
          (hq.addHaar_frontier volume)
      change 0 < volume.real Q at ha
      rw [measureReal_def,h₀,ENNReal.toReal_zero] at ha
      exact ha.false
    obtain ⟨x,hx⟩ := hi
    obtain ⟨y,⟨hy,he⟩,_,⟨t,_,rfl⟩,rfl⟩ := Set.mem_add.mp (interior_subset hx)
    obtain ⟨i,hi⟩ := active_row hw hs hy he
    let b := normals u i w
    let L := normals u i - b • dot w
    have hz : L w = 0 := by
      unfold L
      rw [LinearMap.sub_apply,LinearMap.smul_apply,hw,smul_eq_mul,mul_one]
      exact sub_self b
    have hl (v : V n) (hc : dot w v = c) (r : ℝ) :
        L (v+r • w) = normals u i v - b*c := by
      rw [map_add,map_smul,hz,smul_zero,add_zero]
      simp only [L,LinearMap.sub_apply,LinearMap.smul_apply,hc,smul_eq_mul]
    have hL : L = 0 := by
      apply interior_maximum hx
      rintro _ ⟨v,⟨hv,hc⟩,_,⟨r,_,rfl⟩,rfl⟩
      rw [hl _ hc,hl _ he,hi]
      exact sub_le_sub (hv i) le_rfl
    have eu : u i = b • w := by
      apply (dotProductEquiv ℝ (Fin (n+1))).injective
      rw [map_smul]
      exact sub_eq_zero.mp hL
    have hbi : b * c = h i := by
      change u i ⬝ᵥ y = h i at hi
      rwa [eu,smul_dotProduct,show w ⬝ᵥ y = c from he,smul_eq_mul] at hi
    have hc : 0 ≤ c := by simpa using hs 0 (region_zero _ hh)
    have hb : 0 < b := pos_of_mul_pos_left (hbi.symm ▸ hh i) hc
    have hb₂ : b * b = 1 := by
      have h1 : u i ⬝ᵥ u i = 1 := p.unit i
      rwa [eu,smul_dotProduct,dotProduct_smul,show w ⬝ᵥ w = 1 from hw,
        smul_eq_mul,smul_eq_mul,mul_one] at h1
    have h1 : b = 1 := by nlinarith only [hb,hb₂]
    rw [h1,one_smul] at eu
    rw [h1,one_mul] at hbi
    exact ⟨i,eu.symm,hbi,by rw [← eu,hbi]; exact hr.areas i⟩
  rintro ⟨i,rfl,rfl,e⟩
  exact ⟨p.unit i,fun _ hx => hx i,(p.pos i).trans_eq e.symm⟩

theorem minkowski_existence_exact (hn : 0 < n) (hu : ∀ i, u i ⬝ᵥ u i = 1)
    (hi : Function.Injective u) (hs : Submodule.span ℝ (Set.range u) = ⊤)
    (ha : ∀ i, 0 < a i) (hb : ∑ i, a i • u i = 0) :
    ∃ h, (∀ i, 0 < h i) ∧ FinitePoly (region (normals u) h) ∧ Realizes u a h ∧
      (∀ w c, (dot w w = 1 ∧ (∀ x ∈ region (normals u) h, dot w x ≤ c) ∧
        0 < facetArea (region (normals u) h) w c) ↔
        ∃ i, w = u i ∧ c = h i ∧ facetArea (region (normals u) h) w c = a i) ∧
      ∀ k, Realizes u a k → ∃ v, region (normals u) k = region (normals u) h + {v} := by
  have p : Data u a := ⟨hu,hi,hs,ha,hb⟩
  obtain ⟨h,hh,hr⟩ := p.realize hn
  exact ⟨h,hh,p.poly hh,hr,p.all_normals hh hr,fun _ => p.unique hn hr⟩

end AlgebraicLifting.MinkowskiExist
