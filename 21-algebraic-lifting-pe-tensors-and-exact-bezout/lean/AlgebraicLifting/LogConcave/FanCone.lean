import AlgebraicLifting.LogConcave.FanGeneric

/-! Open cone of support numbers with common maximizing vertices. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.LogConcave.Fan

open Finset Filter Topology Function AlgebraicLifting.Convex
open scoped Pointwise

variable {n : ℕ} {ρ : Type}

variable {L : ρ → U n} {s h k : ρ → ℝ} {A : Set ρ}

def corners (L : ρ → U n) (s : ρ → ℝ) :=
  active L s '' (region L s).extremePoints ℝ

def cone (L : ρ → U n) (s : ρ → ℝ) : Set (ρ → ℝ) :=
  {h | (∀ i, 0 < h i) ∧ ∀ A ∈ corners L s, ∀ i, defect L A i ≠ 0 → 0 < defect L A i h}

theorem cone_feasible (hh : h ∈ cone L s) (ha : A ∈ corners L s) :
    candidate L A h ∈ region L h := by
  intro i
  apply sub_nonneg.mp
  rw [← defect_apply]
  by_cases he : defect L A i = 0
  · rw [he,LinearMap.zero_apply]
  exact (hh.2 A ha i he).le

theorem cone_add (hh : h ∈ cone L s) (hk : k ∈ cone L s) : h + k ∈ cone L s := by
  refine ⟨fun i => add_pos (hh.1 i) (hk.1 i),fun A ha i hi => ?_⟩
  rw [map_add]
  exact add_pos (hh.2 _ ha _ hi) (hk.2 _ ha _ hi)

theorem cone_scale (hh : h ∈ cone L s) {t : ℝ} (ht : 0 < t) : t • h ∈ cone L s := by
  refine ⟨fun i => mul_pos ht (hh.1 i),fun A ha i hi => ?_⟩
  rw [map_smul,smul_eq_mul]
  exact mul_pos ht (hh.2 _ ha _ hi)

variable [Fintype ρ]

theorem cone_open (L : ρ → U n) (s : ρ → ℝ) : IsOpen (cone L s) := by
  classical
  rw [isOpen_iff_mem_nhds]
  intro h hh
  have hp : ∀ᶠ k in 𝓝 h, ∀ i, 0 < k i := by
    rw [eventually_all]
    exact fun i => continuousAt_const.eventually_lt (continuous_apply i).continuousAt (hh.1 i)
  refine hp.and ?_
  rw [eventually_all]
  intro A
  by_cases ha : A ∈ corners L s
  · simp only [ha,forall_const]
    rw [eventually_all]
    intro i
    by_cases he : defect L A i = 0
    · exact Eventually.of_forall fun _ h => (h he).elim
    exact (continuousAt_const.eventually_lt (defect L A i).continuous_of_finiteDimensional.continuousAt
      (hh.2 _ ha _ he)).mono fun _ h _ => h
  exact Eventually.of_forall fun _ h => (ha h).elim

theorem Regular.mem (hs : Regular L s) : s ∈ cone L s := by
  refine ⟨hs.pos,?_⟩
  rintro A ⟨x,hx,rfl⟩ i hi
  refine lt_of_le_of_ne ?_ (Ne.symm (fun he => hi (hs.generic _ _ he)))
  rw [defect_apply,candidate_self hx]
  exact sub_nonneg.mpr (hx.1 i)

theorem Regular.active_eq (hs : Regular L s) {x : V n}
    (hx : x ∈ (region L s).extremePoints ℝ) (h : ρ → ℝ) (i : ρ)
    (hi : i ∈ active L s x) : L i (candidate L (active L s x) h) = h i := by
  have hz : defect L (active L s x) i = 0 := hs.generic _ _ (by
    rw [defect_apply,candidate_self hx]
    exact sub_eq_zero.mpr (Eq.symm hi))
  exact (sub_eq_zero.mp (show h i - L i (candidate L (active L s x) h) = 0 by
    rw [← defect_apply,hz,LinearMap.zero_apply])).symm

/-- A support functional maximized at a reference vertex is maximized by
the same active rows for every feasible deformation. -/
theorem Regular.transport (hs : Regular L s) {x : V n}
    (hx : x ∈ (region L s).extremePoints ℝ) {u : U n}
    (hu : ∀ z ∈ region L s, u z ≤ u x) (h : ρ → ℝ) {y : V n} (hy : y ∈ region L h) :
    u y ≤ u (candidate L (active L s x) h) := by
  let v := candidate L (active L s x) h
  have hl (i) (hi : i ∈ active L s x) : L i (y - v) ≤ 0 := by
    rw [map_sub,show L i v = h i from hs.active_eq hx h i hi]
    exact sub_nonpos.mpr (hy i)
  obtain ⟨t,ht,hm⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (feasible_direction hx.1 _ hl)).exists
  have he := hu _ hm
  rw [map_add,map_smul,smul_eq_mul,map_sub] at he
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right ((add_le_iff_nonpos_right _).mp he) ht)

theorem Regular.sum_eq (hs : Regular L s) (hc : IsCompact (region L 1))
    (hh : h ∈ cone L s) (hk : k ∈ cone L s) :
    region L (h+k) = region L h + region L k := by
  ext y
  constructor
  · intro hy
    by_contra hn
    have hb := (region_body hh.1 hc).add (region_body hk.1 hc)
    obtain ⟨u,r,hu,hr⟩ := geometric_hahn_banach_closed_point hb.convex hb.compact.isClosed hn
    have h0 := region_body hs.pos hc
    obtain ⟨x,hx,hm⟩ := extreme_max h0.compact h0.ne u.toLinearMap
    have ha : active L s x ∈ corners L s := ⟨x,hx,rfl⟩
    have he := hs.transport hx hm _ hy
    rw [map_add (candidate _ _)] at he
    exact hr.not_ge (he.trans (hu _ (Set.add_mem_add (cone_feasible hh ha)
      (cone_feasible hk ha))).le)
  rintro ⟨x,hx,z,hz,rfl⟩ i
  rw [map_add,Pi.add_apply]
  exact add_le_add (hx i) (hz i)

theorem Regular.all_touch (hs : Regular L s) (hc : IsCompact (region L 1))
    (hh : h ∈ cone L s) (i : ρ) : ∃ y ∈ region L h, L i y = h i := by
  obtain ⟨u,hu,he⟩ := hs.essential.touch hs.pos i
  have h0 := region_body hs.pos hc
  obtain ⟨x,hx,hm⟩ := extreme_max h0.compact h0.ne (L i)
  have hi : i ∈ active L s x := le_antisymm (hx.1 i) (he.ge.trans (hm _ hu))
  exact ⟨_,cone_feasible hh ⟨_,hx,rfl⟩,hs.active_eq hx _ _ hi⟩

theorem Regular.facet (hs : Regular L s) (hc : IsCompact (region L 1))
    (hh : h ∈ cone L s) (i : ρ) : ∃ x, L i x = h i ∧ ∀ j, j ≠ i → L j x < h j := by
  classical
  let v : ρ → ℝ := Pi.single i 1
  have ht : Continuous (fun t : ℝ => h + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hn : ∀ᶠ t : ℝ in 𝓝 0, h + t • v ∈ cone L s :=
    ht.continuousAt.eventually ((cone_open L s).eventually_mem (by simpa using hh))
  obtain ⟨t,ht0,hk⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (hn.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨y,hy,he⟩ := hs.all_touch hc hk i
  have hi : h i < L i y := by simp [he,v,ht0]
  have hp := (hh.1 i).trans hi
  refine ⟨(h i / L i y) • y,by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hp.ne'],?_⟩
  intro j hj
  have hj' : L j y ≤ h j := by simpa [v,Pi.single_eq_of_ne hj] using hy j
  rw [map_smul,smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left hj' (div_pos (hh.1 i) hp).le).trans_lt
    (mul_lt_of_lt_one_left (hh.1 j) ((div_lt_one hp).mpr hi))

def Regular.chamber (hs : Regular L s) (hc : IsCompact (region L 1)) : Chamber n ρ where
  L := L
  C := cone L s
  isOpen := cone_open L s
  pos hh := hh.1
  body hh := region_body hh.1 hc
  add := cone_add
  scale hh ht := cone_scale hh ht
  sum_eq := hs.sum_eq hc
  scale_eq := fun {h} {_} _ ht => region_scale L h ht
  facet := hs.facet hc

end AlgebraicLifting.LogConcave.Fan
