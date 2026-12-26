import AlgebraicLifting.PolytopeEuler.Exposed

/-! The anti-isomorphism between the proper nonempty faces of two
mutually polar polytopes, with no simplicity hypothesis. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.PolytopeEuler

open Module Finset Filter Topology

open scoped Classical Pointwise
open AlgebraicLifting.LogConcave LogConcave.Fan
namespace PolarPair

variable {n : ℕ} {s t a b : Finset (V n)}

local instance decV (m : ℕ) : DecidableEq (V m) := fun x y => Classical.propDecidable (x = y)

abbrev hull (s : Finset (V n)) := convexHull ℝ (s : Set (V n))

structure Paired (s t : Finset (V n)) : Prop where
  inside : 0 ∈ interior (hull s)
  other : 0 ∈ interior (hull t)
  fst : hull s = polar (hull t)
  snd : hull t = polar (hull s)

theorem Paired.symm (h : Paired s t) : Paired t s := ⟨h.other,h.inside,h.snd,h.fst⟩

theorem Paired.size (h : Paired s t) : dim s = n+1 := by
  rw [dim_full ⟨_,h.inside⟩,finrank_pi,Fintype.card_fin]

theorem Paired.nonempty (h : Paired s t) : s.Nonempty := nonempty_of_full ⟨_,h.inside⟩

theorem paired_exists (hs : (0 : V n) ∈ interior (hull s)) :
    ∃ t : Finset (V n), Paired s t ∧ Reduced t := by
  have hf : ((polar (hull s)).extremePoints ℝ).Finite := by
    rw [hull,polar_hull]
    exact finite_vertices _ _
  have hc : Convex ℝ (polar (hull s)) := by rw [hull,polar_hull]; exact region_convex _ _
  have hi : 0 ∈ interior (polar (hull s)) := by
    rw [hull,polar_hull,mem_interior_iff_mem_nhds]
    have he : ∀ᶠ x in 𝓝 (0 : V n), ∀ y : ↥s, dot y.val x < 1 := by
      rw [eventually_all]
      exact fun y => (dot y.val).continuous_of_finiteDimensional.continuousAt.eventually_lt
        continuousAt_const (by rw [map_zero]; exact one_pos)
    exact he.mono fun x hx y => (hx y).le
  have hk : IsCompact (polar (hull s)) := by
    have hcl : IsClosed (polar (hull s)) := by rw [hull,polar_hull]; exact region_closed _ _
    obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hs)
    let z := r/2
    have hz : 0 < z := by unfold z; positivity
    have hlt : z < r := by unfold z; linarith
    apply (isCompact_Icc (a := fun _ => -z⁻¹) (b := fun _ => z⁻¹)).of_isClosed_subset hcl
    intro x hx
    constructor
    · intro j
      have e : x ⬝ᵥ (-Pi.single j z) ≤ 1 := hx _ (h (by
        rw [Metric.mem_ball,dist_zero_right,norm_neg,Pi.norm_single,Real.norm_of_nonneg hz.le]
        exact hlt))
      rw [dotProduct_neg,dotProduct_single,← neg_mul,← le_div_iff₀ hz,one_div] at e
      exact neg_le.mp e
    intro j
    have e : x ⬝ᵥ Pi.single j z ≤ 1 := hx _ (h (by
      rw [Metric.mem_ball,dist_zero_right,Pi.norm_single,Real.norm_of_nonneg hz.le]
      exact hlt))
    rwa [dotProduct_single,← le_div_iff₀ hz,one_div] at e
  have he : hull hf.toFinset = polar (hull s) := by
    rw [hull,Set.Finite.coe_toFinset,← hf.isClosed_convexHull ℝ |>.closure_eq]
    exact closure_convexHull_extremePoints hk hc
  refine ⟨hf.toFinset,⟨hs,he.symm ▸ hi,?_,he⟩,reduced_of_vertices hf.coe_toFinset hc⟩
  rw [he]
  refine Set.Subset.antisymm (fun x hx y hy => (dot_comm x y).le.trans (hy _ hx)) ?_
  intro x hx
  by_contra hn
  obtain ⟨f,r,hf',hr⟩ := geometric_hahn_banach_closed_point (convex_convexHull _ _)
    (s.finite_toSet.isClosed_convexHull ℝ) hn
  have hr₀ := hf' 0 (interior_subset hs)
  rw [map_zero] at hr₀
  obtain ⟨u,hu⟩ := (dotProductEquiv ℝ (Fin (n+1))).surjective (r⁻¹ • f.toLinearMap)
  have hm (y : V n) : dot u y = r⁻¹ * f y := by
    rw [dot,hu,LinearMap.smul_apply,smul_eq_mul]
    rfl
  have hp : u ∈ polar (hull s) := by
    intro y hy
    rw [hm,inv_mul_le_iff₀ hr₀,mul_one]
    exact (hf' y hy).le
  have hb := hx u hp
  rw [dot_comm,hm,inv_mul_le_iff₀ hr₀,mul_one] at hb
  exact hr.not_ge hb

def dual (t a : Finset (V n)) := t.filter fun u => ∀ x ∈ a, dot x u = 1

theorem dual_anti (t : Finset (V n)) (ha : a ⊆ b) : dual t b ⊆ dual t a :=
  fun _ hu => mem_filter.mpr ⟨(mem_filter.mp hu).1,fun x hx => (mem_filter.mp hu).2 x (ha hx)⟩

theorem Paired.witness (h : Paired s t) (ha : a ∈ (faces s).erase s) :
    ∃ u ∈ hull t, (∀ x ∈ a, dot x u = 1) ∧ ∀ x ∈ s \ a, dot x u < 1 := by
  obtain ⟨f,r,hr,he,hl⟩ := support_strict (t := a) (s := s)
    (mem_insert_of_mem ha) h.inside
  rw [map_zero] at hr
  obtain ⟨u,hu⟩ := (dotProductEquiv ℝ (Fin (n+1))).surjective (r⁻¹ • f)
  have hm (x : V n) : dot x u = r⁻¹ * f x := by
    rw [dot_comm,dot,hu,LinearMap.smul_apply,smul_eq_mul]
  have he' (x) (hx : x ∈ a) : dot x u = 1 := by rw [hm,he _ hx,inv_mul_cancel₀ hr.ne']
  have hl' (x) (hx : x ∈ s \ a) : dot x u < 1 := by
    rw [hm,inv_mul_lt_iff₀ hr,mul_one]
    exact hl x hx
  refine ⟨u,?_,he',hl'⟩
  rw [h.snd,hull,polar_hull]
  intro y
  by_cases hy : y.val ∈ a
  · exact (he' _ hy).le
  exact (hl' _ (mem_sdiff.mpr ⟨y.property,hy⟩)).le

theorem Paired.duality (h : Paired s t) (ha : a ∈ (faces s).erase s) :
    dual t a ∈ (faces t).erase t ∧ dual s (dual t a) = a := by
  obtain ⟨u,hu,he,hl⟩ := h.witness ha
  have hs := face_sub (mem_erase.mp ha).2
  let L := ∑ x ∈ a, dot x
  let F := {z ∈ hull t | ∀ y ∈ hull t, L y ≤ L z}
  have hf : IsExposed ℝ (hull t) F := fun _ => ⟨LinearMap.toContinuousLinearMap L,rfl⟩
  have hle (y) (hy : y ∈ hull t) (x) (hx : x ∈ a) : dot x y ≤ 1 :=
    (dot_comm _ _).le.trans ((show y ∈ polar (hull s) from h.snd ▸ hy) x
      (subset_convexHull ℝ _ (hs hx)))
  have hm (z) (hz : z ∈ hull t) : z ∈ F ↔ ∀ x ∈ a, dot x z = 1 := by
    have e : L u = ∑ _x ∈ a, (1 : ℝ) := by rw [LinearMap.sum_apply]; exact sum_congr rfl he
    constructor
    · intro h'
      apply (sum_eq_sum_iff_of_le (hle z hz)).mp
      refine le_antisymm (sum_le_sum (hle z hz)) ?_
      have q := h'.2 u hu
      rw [e] at q
      simpa only [L,LinearMap.sum_apply] using q
    intro h'
    refine ⟨hz,fun y hy => ?_⟩
    simp only [L,LinearMap.sum_apply]
    exact sum_le_sum fun x hx => (hle y hy x hx).trans_eq (h' x hx).symm
  have hu' := (hm u hu).mpr he
  have hd : (dual t a : Set (V n)) = (t : Set (V n)) ∩ F := by
    ext y
    simp only [dual,mem_coe,mem_filter,Set.mem_inter_iff]
    exact and_congr_right fun hy => (hm y (subset_convexHull ℝ _ hy)).symm
  have hg : hull (dual t a) = F := by rw [hull,hd]; exact exposed_hull hf
  obtain ⟨b,hb,hb'⟩ := exposed_label ⟨u,hu'⟩ hf
  have hb'' : b = dual t a := coe_inj.mp (hb'.trans hd.symm)
  subst b
  refine ⟨mem_erase.mpr ⟨?_,hb⟩,Subset.antisymm ?_ ?_⟩
  · intro h'
    rw [h'] at hg
    obtain ⟨x,hx⟩ := face_nonempty h.nonempty (mem_erase.mp ha).2
    have ht := interior_subset h.other
    have hh := (hm 0 ht).mp (hg ▸ ht) x hx
    exact zero_ne_one ((map_zero _).symm.trans hh)
  · intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    by_contra hn
    apply (hl x (mem_sdiff.mpr ⟨hx,hn⟩)).not_ge
    exact convexHull_min (s := (dual t a : Set (V n))) (fun y hy => ((dot_comm x y).trans
      (hx' y hy)).ge) (convex_halfSpace_ge (dot x).isLinear 1) (show u ∈ hull (dual t a) from hg.symm ▸ hu')
  intro x hx
  exact mem_filter.mpr ⟨hs hx,fun y hy => (dot_comm y x).trans ((mem_filter.mp hy).2 x hx)⟩

end PolarPair

end AlgebraicLifting.PolytopeEuler

