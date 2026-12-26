import AlgebraicLifting.HStar.Restriction

/-! A simplicial subdivision represented by its nonnegative barycentric lifts. No generic position is assumed. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStar
open Ehrhart MixedVolume Finset Polynomial
open scoped Pointwise

open Filter Topology Module
variable {α ι : Type} [Fintype α] [Fintype ι] {v : α → ι → ℝ}

/-- Downward closure is formulated in terms of supports. Thus an entire
simplex can be recovered from any lift with its full support. -/
structure Subdivision (v : α → ι → ℝ) where
  good : (α → ℝ) → Prop
  nonneg : ∀ {z}, good z → 0 ≤ z
  face : ∀ {z u}, good z → 0 ≤ u → (∀ i, z i = 0 → u i = 0) → good u
  cover : ∀ x ∈ cone (liftMap v), ∃ z, good z ∧ liftMap v z = x
  unique : ∀ {z u}, good z → good u → liftMap v z = liftMap v u → z = u

def ray [DecidableEq α] (i : α) : α → ℝ := Pi.single i 1

omit [Fintype ι] in
theorem lift_ray [DecidableEq α] (v : α → ι → ℝ) (i : α) :
    liftMap v (ray i) = (1,v i) := by
  ext <;> simp [liftMap,ray,Pi.single_apply,ite_smul]

omit [Fintype α] in
theorem ray_nn [DecidableEq α] (i : α) : 0 ≤ ray i := by
  intro j
  simp [ray,Pi.single_apply]
  split <;> norm_num

theorem positive_lift {z : α → ℝ} (hz : 0 ≤ z) {i : α} (hi : 0 < z i)
    (hv : v i ∈ interior (convexHull ℝ (Set.range v))) :
    liftMap v z ∈ interior (cone (liftMap v)) := by
  classical
  let u := z - z i • ray i
  have hu : 0 ≤ u := by
    intro j
    by_cases h : j = i
    · simp [u,ray,h]
    simpa [u,ray,h] using (show 0 ≤ z j from hz j)
  have hi' : liftMap v (ray i) ∈ interior (cone (liftMap v)) := by
    rw [lift_ray,cone_open_slice v one_pos,one_smul]
    exact hv
  have h := cone_interior_add hi' (show liftMap v u ∈ cone (liftMap v) from ⟨_,hu,rfl⟩) hi
  rwa [show u = _ from rfl,map_sub,map_smul,sub_add_cancel] at h

namespace Subdivision
variable (D : Subdivision v)

def unused (i : α) : Prop := ∀ z, D.good z → z i = 0

/-- Every nonzero lift of an unused point meets at least two rays. -/
theorem two_rays (hinj : Function.Injective v) {x : α} (hx : D.unused x)
    {z : α → ℝ} (hz : D.good z) (he : liftMap v z = (1,v x)) (j : α) :
    ∃ i, 0 < z i ∧ i ≠ j := by
  by_contra! h
  have h₀ (i : α) (hi : i ≠ j) : z i = 0 := by
    apply le_antisymm _ (D.nonneg hz i)
    exact not_lt.mp (fun hp => hi (h i hp))
  have hj : z j = 1 := by
    have h₁ : ∑ i, z i = 1 := congrArg Prod.fst he
    rwa [sum_eq_single_of_mem j (mem_univ _) (fun i _ hi => h₀ i hi)] at h₁
  have hj' : j = x := by
    apply hinj
    have h₁ : ∑ i, z i • v i = v x := congrArg Prod.snd he
    rwa [sum_eq_single_of_mem j (mem_univ _) (fun i _ hi => by rw [h₀ i hi,zero_smul]),
      hj,one_smul] at h₁
  rw [hj',hx _ hz] at hj
  exact zero_ne_one hj

/-- Nearby lifts contain the support of the central lift. Exclude
the finitely many subhulls missing the given point. -/
theorem nearby [LinearOrder α] {x : ι → ℝ} (hx : x ∈ interior (convexHull ℝ (Set.range v)))
    {z : α → ℝ} (hz : D.good z) (he : liftMap v z = (1,x)) :
    ∀ᶠ y in 𝓝 ((1 : ℝ),x), ∃ p, D.good p ∧ liftMap v p = y ∧ ∀ i, p i = 0 → z i = 0 := by
  classical
  let S (s : Finset α) := convexHull ℝ (Set.range (fun i : s => v i))
  let U := (interior (convexHull ℝ (Set.range v))) ∩
    {y | ∀ s, y ∈ S s → x ∈ S s}
  have hu : U ∈ 𝓝 x := by
    refine inter_mem (isOpen_interior.mem_nhds hx) ?_
    apply eventually_all.mpr
    intro s
    by_cases hs : x ∈ S s
    · exact Eventually.of_forall fun _ _ => hs
    have hc : IsClosed (S s) := ((Set.finite_range _).isCompact_convexHull ℝ).isClosed
    filter_upwards [hc.isOpen_compl.mem_nhds hs] with y hy h
    exact (hy h).elim
  let W := {y : Space ι | 0 < y.1 ∧ y.1⁻¹ • y.2 ∈ U}
  have hw : W ∈ 𝓝 (1,x) := by
    have hc : ContinuousAt (fun y : Space ι => y.1⁻¹ • y.2) (1,x) :=
      (continuous_fst.continuousAt.inv₀ one_ne_zero).smul continuous_snd.continuousAt
    have hn : {y : Space ι | 0 < y.1} ∈ 𝓝 (1,x) :=
      (isOpen_lt continuous_const continuous_fst).mem_nhds (show (0 : ℝ) < 1 from one_pos)
    have hu' : U ∈ 𝓝 ((1 : ℝ)⁻¹ • x) := by simpa using hu
    exact inter_mem hn (hc.preimage_mem_nhds hu')
  filter_upwards [hw] with y hy
  obtain ⟨hy₀,hyi,hy'⟩ := hy
  have hym : y ∈ cone (liftMap v) :=
    (cone_point v hy₀ _).mpr ((Set.mem_smul_set_iff_inv_smul_mem₀ hy₀.ne' _ _).mpr
      (interior_subset hyi))
  obtain ⟨p,hp,hpe⟩ := D.cover _ hym
  let s := univ.filter fun i => 0 < p i
  have hs : extend s (fun i => p i) = p := by
    funext i
    by_cases hi : i ∈ s
    · exact extend_apply _ (fun j => p j) ⟨i,hi⟩
    rw [extend_zero _ _ _ hi]
    exact le_antisymm (D.nonneg hp i) (not_lt.mp fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩))
  refine ⟨p,hp,hpe,?_⟩
  have hys : y ∈ cone ((liftMap v).comp (extend s)) :=
    ⟨fun i => p i,fun i => D.nonneg hp i,by rw [LinearMap.comp_apply,hs,hpe]⟩
  rw [restricted_lift] at hys
  have hxs := hy' s ((Set.mem_smul_set_iff_inv_smul_mem₀ hy₀.ne' _ _).mp
    ((cone_point _ hy₀ y.2).mp hys))
  have hm : (1,x) ∈ cone ((liftMap v).comp (extend s)) := by
    rw [restricted_lift,lift_hull]
    exact hxs
  obtain ⟨u,hu,hue⟩ := hm
  have hzero (i : α) (hi : p i = 0) : extend s u i = 0 :=
    extend_zero _ _ _ (fun h => (mem_filter.mp h).2.ne' hi)
  have hzu := D.unique hz (D.face hp (extend_nonneg _ hu) hzero)
    (he.trans (show liftMap v (extend s u) = _ from hue).symm)
  rw [hzu]
  exact hzero

/-- Every face through an interior point lies in a full-dimensional cell. -/
theorem large_coface [LinearOrder α] {x : ι → ℝ} (hx : x ∈ interior (convexHull ℝ (Set.range v)))
    {z : α → ℝ} (hz : D.good z) (he : liftMap v z = (1,x)) :
    ∃ p, D.good p ∧ (∀ i, p i = 0 → z i = 0) ∧
      Fintype.card ι + 1 ≤ (univ.filter fun i => 0 < p i).card := by
  classical
  let W := {y | ∃ p, D.good p ∧ liftMap v p = y ∧ ∀ i, p i = 0 → z i = 0}
  have hw : (interior W).Nonempty :=
    ⟨(1,x),mem_interior_iff_mem_nhds.mpr (D.nearby hx hz he)⟩
  let L s := ((liftMap v).comp (extend s)).range
  obtain ⟨y,hy,hgen⟩ := avoid_subspaces L hw
  obtain ⟨p,hp,hpe,hp'⟩ := interior_subset hy
  let s := univ.filter fun i => 0 < p i
  have hs : extend s (fun i => p i) = p := by
    funext i
    by_cases hi : i ∈ s
    · exact extend_apply _ (fun j => p j) ⟨i,hi⟩
    rw [extend_zero _ _ _ hi]
    exact le_antisymm (D.nonneg hp i) (not_lt.mp fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩))
  have hr : L s = ⊤ := hgen s ⟨(fun i => p i),by rw [LinearMap.comp_apply,hs,hpe]⟩
  refine ⟨p,hp,hp',?_⟩
  have hc := LinearMap.finrank_le_finrank_of_surjective
    (LinearMap.range_eq_top.mp (show ((liftMap v).comp (extend s)).range = ⊤ from hr))
  rw [Module.finrank_pi,Fintype.card_coe,Module.finrank_prod,Module.finrank_self,
    Module.finrank_pi,Nat.add_comm] at hc
  exact hc


/-- A proper face through an interior point has a neighboring cell
with an extra vertex. Move opposite to an omitted ray. -/
theorem extra_ray [LinearOrder α] {x : ι → ℝ} (hx : x ∈ interior (convexHull ℝ (Set.range v)))
    {z : α → ℝ} (hz : D.good z) (he : liftMap v z = (1,x))
    {p : α → ℝ} (hp : D.good p) {i : α} (hi : 0 < p i) (hzi : z i = 0) :
    ∃ q, D.good q ∧ (∀ j, q j = 0 → z j = 0) ∧ ∃ j, 0 < q j ∧ p j = 0 := by
  have ht : Tendsto (fun t : ℝ => ((1 : ℝ),x) - t • ((1 : ℝ),v i))
      (𝓝[>] 0) (𝓝 (1,x)) := by
    simpa using ((show Continuous (fun t : ℝ => ((1 : ℝ),x) - t • ((1 : ℝ),v i))
      by fun_prop).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨t,⟨q,hq,hqe,hs⟩,ht'⟩ := ((ht.eventually (D.nearby hx hz he)).and self_mem_nhdsWithin).exists
  change 0 < t at ht'
  refine ⟨q,hq,hs,?_⟩
  by_contra! hn
  have h : D.good (q + t • ray i) := by
    apply D.face hp (add_nonneg (D.nonneg hq) (smul_nonneg ht'.le (ray_nn i)))
    intro j hj
    have hj' : j ≠ i := fun e => hi.ne' (e ▸ hj)
    have hqj : q j = 0 := le_antisymm (not_lt.mp fun h => hn _ h hj) (D.nonneg hq _)
    simp [ray,hj',hqj]
  have heq := D.unique hz h (by rw [map_add,map_smul,lift_ray,hqe,sub_add_cancel,he])
  have hz' := congrFun heq i
  rw [hzi,Pi.add_apply,Pi.smul_apply,show ray i i = (1 : ℝ) by simp [ray],smul_eq_mul,mul_one] at hz'
  exact (add_pos_of_nonneg_of_pos (show 0 ≤ q i from D.nonneg hq _) ht').ne hz'

end Subdivision

end AlgebraicLifting.HStar
