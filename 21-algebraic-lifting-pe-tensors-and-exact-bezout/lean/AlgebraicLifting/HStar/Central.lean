import AlgebraicLifting.HStar.Faces

/-! A compatible subdivision with all radial boundary edges and no other interior vertices. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStar
open Ehrhart MixedVolume Finset Polynomial
open scoped Pointwise

open Filter Topology
variable {α ι : Type} [LinearOrder α] [Fintype α] [Fintype ι] {v : α → ι → ℝ}

def energy (v : α → ι → ℝ) : (α → ℝ) →ₗ[ℝ] ℝ where
  toFun z := ∑ j, z j * ∑ k, (v j k)^2
  map_add' z u := by simp [add_mul,sum_add_distrib]
  map_smul' t z := by simp [mul_assoc,mul_sum]

/-- Strict separation of every lifted vertex by a translated paraboloid. -/
theorem strict_energy (hinj : Function.Injective v) {i : α} {d : α → ℝ}
    (hd : liftMap v d = 0) (h : ∀ j, j ≠ i → 0 ≤ d j) :
    0 ≤ energy v d ∧ (energy v d = 0 → d = 0) := by
  have h₀ : ∑ j, d j = 0 := congrArg Prod.fst hd
  have h₁ (k : ι) : ∑ j, d j * v j k = 0 := by
    have he : (∑ j, d j • v j) k = 0 := congrFun (congrArg Prod.snd hd) k
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using he
  let a (j : α) := ∑ k, (v j k - v i k)^2
  have he : energy v d = ∑ j, d j * a j := by
    change ∑ j, d j * ∑ k, v j k ^ 2 = _
    simp only [a,mul_sum]
    rw [sum_comm,sum_comm (s := (univ : Finset α)) (t := (univ : Finset ι))]
    apply sum_congr rfl
    intro k _
    have ht : ∑ j, d j * (v j k - v i k)^2 = ∑ j,
        (d j * v j k ^ 2 - d j * v j k * (2 * v i k) + d j * v i k ^ 2) :=
      sum_congr rfl fun j _ => by ring
    rw [ht,sum_add_distrib,sum_sub_distrib,← sum_mul,← sum_mul,h₁,h₀]
    ring
  have hp (j : α) (hj : j ≠ i) : 0 < a j := by
    obtain ⟨k,hk⟩ := Function.ne_iff.mp (hinj.ne hj)
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨k,mem_univ _,sq_pos_of_ne_zero (sub_ne_zero.mpr hk)⟩
  have hn (j : α) (_ : j ∈ (univ : Finset α)) : 0 ≤ d j * a j := by
    by_cases hj : j = i
    · simp [a,hj]
    exact mul_nonneg (h j hj) (hp j hj).le
  rw [he]
  refine ⟨sum_nonneg hn,fun hz => ?_⟩
  have hz' (j : α) (hj : j ≠ i) : d j = 0 :=
    (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hn).mp hz j (mem_univ _))).resolve_right
      (hp j hj).ne'
  rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hj => hz' j hj)] at h₀
  exact funext fun j => if hj : j = i then hj.symm ▸ h₀ else hz' j hj

/-- Maximize the weight of the center, minimize the quadratic cost, then
break remaining ties in the fixed vertex order. -/
def preferred (v : α → ι → ℝ) (o : α) (z : α → ℝ) : Prop :=
  0 ≤ z ∧ ∀ d, liftMap v d = 0 → (∀ i, z i = 0 → 0 ≤ d i) →
    d o ≤ 0 ∧ (d o = 0 → 0 ≤ energy v d ∧ (energy v d = 0 → ¬ descent d))

theorem preferred_exists (o : α) (x : Space ι) (hx : x ∈ cone (liftMap v)) :
    ∃ z, preferred v o z ∧ liftMap v z = x := by
  let S := {z : α → ℝ | 0 ≤ z ∧ liftMap v z = x}
  have hc : IsCompact S := compact_lifts v x
  obtain ⟨u,hu,hmax⟩ := hc.exists_isMaxOn hx (continuous_apply o).continuousOn
  let T := S ∩ {z | z o = u o}
  have ht : IsCompact T := hc.inter_right (isClosed_eq (continuous_apply _) continuous_const)
  obtain ⟨w,hw,hmin⟩ := ht.exists_isMinOn ⟨u,hu,rfl⟩ (energy v).continuous_of_finiteDimensional.continuousOn
  let U := T ∩ {z | energy v z = energy v w}
  have hk : IsCompact U := ht.inter_right
    (isClosed_eq (energy v).continuous_of_finiteDimensional continuous_const)
  obtain ⟨_,_,⟨z,hz⟩,hsub,hlex,_⟩ := minimize_coords U hk ⟨w,hw,rfl⟩ univ
  obtain ⟨⟨⟨hz₀,hze⟩,hzo⟩,hzw⟩ := hsub hz
  refine ⟨z,⟨hz₀,?_⟩,hze⟩
  intro d hd h
  have hh : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i, 0 ≤ z i + r * d i := by
    apply eventually_all.mpr
    intro i
    rcases (show 0 ≤ z i from hz₀ i).eq_or_lt with he|hp
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact add_nonneg (hz₀ i) (mul_nonneg (le_of_lt hr) (h i he.symm))
    have hf : Continuous (fun r => z i + r * d i) := by fun_prop
    exact (((hf.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
      (lt_mem_nhds (show 0 < z i + 0 * d i by simpa using hp))).mono fun _ hu' => le_of_lt hu'
  obtain ⟨r,hr,hr'⟩ := (hh.and self_mem_nhdsWithin).exists
  change 0 < r at hr'
  have hy : z + r • d ∈ S := ⟨hr,by rw [map_add,map_smul,hd,smul_zero,add_zero,hze]⟩
  change z o = u o at hzo
  change energy v z = energy v w at hzw
  constructor
  · have hm : z o + r * d o ≤ u o := hmax hy
    exact nonpos_of_mul_nonpos_right (by linarith : r * d o ≤ 0) hr'
  intro ho
  have hyt : z + r • d ∈ T := ⟨hy,by simp [hzo,ho]⟩
  constructor
  · have hm : energy v w ≤ energy v (z + r • d) := hmin hyt
    rw [map_add,map_smul,smul_eq_mul] at hm
    exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ r * energy v d) hr'
  rintro he ⟨i,hdi,hpre⟩
  have hyu : z + r • d ∈ U := ⟨hyt,by simp [hzw,he]⟩
  have hle := hlex _ hz _ hyu i (mem_univ _) (fun j hj => by simp [hpre j hj])
  exact (not_lt_of_ge hle) (add_lt_of_neg_right (z i) (mul_neg_of_pos_of_neg hr' hdi))

theorem preferred_unique {o : α} {z u : α → ℝ} (hz : preferred v o z)
    (hu : preferred v o u) (he : liftMap v z = liftMap v u) : z = u := by
  have h := hz.2 (u-z) (by rw [map_sub,he,sub_self]) (by
    intro i hi
    rw [Pi.sub_apply,hi,sub_zero]
    exact hu.1 i)
  have h' := hu.2 (z-u) (by rw [map_sub,he,sub_self]) (by
    intro i hi
    rw [Pi.sub_apply,hi,sub_zero]
    exact hz.1 i)
  rw [← neg_sub,Pi.neg_apply,map_neg] at h'
  have h₀ : (u-z) o = 0 := le_antisymm h.1 (neg_nonpos.mp h'.1)
  have hw := h.2 h₀
  have hw' := h'.2 (by rw [h₀,neg_zero])
  have h₁ := le_antisymm (neg_nonneg.mp hw'.1) hw.1
  by_contra hn
  exact (descent_or_neg (sub_ne_zero.mpr (Ne.symm hn))).elim (hw.2 h₁)
    (hw'.2 (by rw [h₁,neg_zero]))

def central (v : α → ι → ℝ) (o : α) : Subdivision v where
  good := preferred v o
  nonneg hz := hz.1
  face hz hu hs := ⟨hu,fun d hd h => hz.2 d hd (fun i hi => h i (hs i hi))⟩
  cover := preferred_exists o
  unique := preferred_unique

theorem central_unused {o x : α} (h : x ≠ o)
    (hx : v x ∈ interior (convexHull ℝ (Set.range v))) : (central v o).unused x := by
  intro z hz
  by_contra hne
  have hh : (1,v x) ∈ interior (cone (liftMap v)) := by
    rw [cone_open_slice _ one_pos,one_smul]
    exact hx
  have ht : Tendsto (fun t : ℝ => ((1 : ℝ),v x) - t • ((1 : ℝ),v o))
      (𝓝[>] 0) (𝓝 (1,v x)) := by
    simpa using ((show Continuous (fun t : ℝ => ((1 : ℝ),v x) - t • ((1 : ℝ),v o))
      by fun_prop).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨t,⟨u,hu,he⟩,ht'⟩ := ((ht.eventually (mem_interior_iff_mem_nhds.mp hh)).and
    self_mem_nhdsWithin).exists
  let d := u + t • ray o - ray x
  have hd : liftMap v d = 0 := by
    rw [show d = _ from rfl,map_sub,map_add,map_smul,lift_ray,lift_ray,he,sub_add_cancel,sub_self]
  have hn (i : α) (hi : z i = 0) : 0 ≤ d i := by
    have hi' : i ≠ x := fun e => hne (e ▸ hi)
    simpa [d,ray,hi'] using add_nonneg (show 0 ≤ u i from hu i)
      (mul_nonneg (le_of_lt ht') (show 0 ≤ ray o i from ray_nn o i))
  have hb := ((show preferred v o z from hz).2 _ hd hn).1
  change 0 < t at ht'
  simp [d,ray,h.symm] at hb
  linarith [show 0 ≤ u o from hu o]

theorem central_edge (hinj : Function.Injective v) {o : α}
    (ho : v o ∈ interior (convexHull ℝ (Set.range v))) {i : α}
    (hi : i = o ∨ v i ∉ interior (convexHull ℝ (Set.range v))) :
    (central v o).good (ray o + ray i) := by
  refine ⟨add_nonneg (ray_nn _) (ray_nn _),?_⟩
  intro d hd h
  have hn (j : α) (hj : j ≠ i) (hj' : j ≠ o) : 0 ≤ d j :=
    h j (by simp [ray,hj,hj'])
  constructor
  · by_contra! hp
    rcases hi with rfl|hi
    · have h₀ : ∑ j, d j = 0 := congrArg Prod.fst hd
      exact h₀.not_gt (sum_pos' (fun j _ => if hj : j = i then hj.symm ▸ hp.le
        else hn j hj hj) ⟨i,mem_univ _,hp⟩)
    have hio : o ≠ i := fun e => hi (e ▸ ho)
    let M := max 1 (-d i)
    have hm : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
    let u := d + M • ray i
    have hu : 0 ≤ u := by
      intro j
      by_cases hj : j = i
      · simp [u,hj,ray]
        linarith [show -d i ≤ M from le_max_right _ _]
      by_cases hj' : j = o
      · simpa [u,hj,hj',ray,hio] using hp.le
      simpa [u,hj,ray] using hn j hj hj'
    have h' := positive_lift (v := v) hu (i := o) (by simpa [u,ray,hio] using hp) ho
    rw [show u = _ from rfl,map_add,hd,zero_add,map_smul,lift_ray,Prod.smul_mk,smul_eq_mul,
      mul_one,cone_open_slice _ hm] at h'
    exact hi ((Set.smul_mem_smul_set_iff₀ hm.ne' _ _).mp h')
  intro hz
  obtain ⟨h₁,h₂⟩ := strict_energy hinj hd
    (fun j hj => if hj' : j = o then hj'.symm ▸ hz.ge else hn j hj hj')
  refine ⟨h₁,fun he => ?_⟩
  rw [h₂ he]
  exact fun ⟨_,h',_⟩ => (lt_irrefl _ h')

end AlgebraicLifting.HStar
