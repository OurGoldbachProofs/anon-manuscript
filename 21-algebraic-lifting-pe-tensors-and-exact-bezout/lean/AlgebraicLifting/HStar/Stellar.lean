import AlgebraicLifting.HStar.Faces

/-! Stellar subdivision at an unused point. A new cell omits at least one ray in the supporting face. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStar
open Ehrhart MixedVolume Finset Polynomial
open scoped Pointwise

variable {α ι : Type} [LinearOrder α] [Fintype α] [Fintype ι] {v : α → ι → ℝ}

def collapse (x : α) (z w : α → ℝ) : α → ℝ := w - w x • ray x + w x • z

omit [Fintype α] in
theorem collapse_ne {x i : α} (hi : i ≠ x) (z w : α → ℝ) :
    collapse x z w i = w i + w x * z i := by simp [collapse,ray,hi]

omit [Fintype α] in
theorem collapse_eq {x : α} {z : α → ℝ} (hz : z x = 0) (w : α → ℝ) :
    collapse x z w x = 0 := by simp [collapse,ray,hz]

omit [Fintype ι] in
theorem lift_collapse {x : α} {z : α → ℝ} (he : liftMap v z = (1,v x)) (w : α → ℝ) :
    liftMap v (collapse x z w) = liftMap v w := by
  rw [collapse,map_add,map_sub,map_smul,map_smul,he,lift_ray,sub_add_cancel]

namespace Subdivision

variable {D : Subdivision v} {x : α} {z : α → ℝ}

def subdivided (D : Subdivision v) (x : α) (z w : α → ℝ) : Prop :=
  0 ≤ w ∧ D.good (collapse x z w) ∧ (∃ i, 0 < z i ∧ w i = 0)

theorem collapse_face (hx : D.unused x) (hz : D.good z) {p u : α → ℝ}
    (hp : D.subdivided x z p) (hu : 0 ≤ u) (hs : ∀ i, p i = 0 → u i = 0) :
    D.subdivided x z u := by
  have hzx := hx _ hz
  obtain ⟨hp,hc,i,hi,hi'⟩ := hp
  refine ⟨hu,D.face hc ?_ ?_,i,hi,hs i hi'⟩
  · intro j
    by_cases hj : j = x
    · rw [hj,collapse_eq hzx,Pi.zero_apply]
    rw [collapse_ne hj]
    exact add_nonneg (hu _) (mul_nonneg (hu _) (D.nonneg hz _))
  intro j hj
  by_cases hj' : j = x
  · rw [hj',collapse_eq hzx]
  rw [collapse_ne hj'] at hj ⊢
  obtain ⟨hpj,hpj'⟩ := (add_eq_zero_iff_of_nonneg (show 0 ≤ p j from hp _)
    (mul_nonneg (show 0 ≤ p x from hp _) (D.nonneg hz _))).mp hj
  rw [hs j hpj,zero_add]
  exact mul_eq_zero.mpr ((mul_eq_zero.mp hpj').imp_left (hs x))

theorem collapse_cover (hx : D.unused x) (hz : D.good z) (he : liftMap v z = (1,v x))
    (y : Space ι) (hy : y ∈ cone (liftMap v)) :
    ∃ p, D.subdivided x z p ∧ liftMap v p = y := by
  obtain ⟨u,hu,hue⟩ := D.cover _ hy
  have hzx := hx _ hz
  have hux := hx _ hu
  let s := univ.filter (fun i => 0 < z i)
  have hs : s.Nonempty := by
    by_contra h
    have hz' : ∑ i, z i = 0 := sum_eq_zero fun i _ => le_antisymm
      (not_lt.mp fun hi => h ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩) (D.nonneg hz _)
    exact zero_ne_one (hz'.symm.trans (congrArg Prod.fst he))
  obtain ⟨i,hi,hmin⟩ := s.exists_min_image (fun j => u j / z j) hs
  have hi' := (mem_filter.mp hi).2
  let t := u i / z i
  have ht : 0 ≤ t := div_nonneg (D.nonneg hu _) hi'.le
  let p := u - t • z + t • ray x
  have hpx : p x = t := by simp [p,hux,hzx,ray]
  have hpc : collapse x z p = u := by
    rw [collapse,hpx,show p = _ from rfl,add_sub_cancel_right,sub_add_cancel]
  refine ⟨p,⟨?_,by rw [hpc]; exact hu,i,hi',?_⟩,by rw [← lift_collapse he,hpc,hue]⟩
  · apply add_nonneg _ (smul_nonneg ht (ray_nn x))
    intro j
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,sub_nonneg]
    rcases (show 0 ≤ z j from D.nonneg hz j).eq_or_lt with hj|hj
    · rw [← hj,mul_zero]
      exact D.nonneg hu _
    exact (le_div_iff₀ hj).mp (hmin j (mem_filter.mpr ⟨mem_univ _,hj⟩))
  have hix : i ≠ x := fun h => hi'.ne' (h.symm ▸ hzx)
  simp [p,t,ray,hix,div_mul_cancel₀ _ hi'.ne']

theorem collapse_le {u w : α → ℝ} (hzx : z x = 0)
    (hu : D.subdivided x z u) (hw : D.subdivided x z w)
    (he : collapse x z u = collapse x z w) : u x ≤ w x := by
  obtain ⟨i,hi,hi'⟩ := hw.2.2
  have hix : i ≠ x := fun h => hi.ne' (h.symm ▸ hzx)
  have hh := congrFun he i
  rw [collapse_ne hix,collapse_ne hix,hi',zero_add] at hh
  exact le_of_mul_le_mul_right ((le_add_of_nonneg_left (hu.1 i)).trans hh.le) hi

def stellar (hx : D.unused x) (hz : D.good z) (he : liftMap v z = (1,v x)) :
    Subdivision v where
  good := D.subdivided x z
  nonneg hp := hp.1
  face := collapse_face hx hz
  cover := collapse_cover hx hz he
  unique := by
    intro p u hp hu h
    have hc := D.unique hp.2.1 hu.2.1 (by rw [lift_collapse he,lift_collapse he,h])
    have hpx := le_antisymm (collapse_le (hx _ hz) hp hu hc) (collapse_le (hx _ hz) hu hp hc.symm)
    rw [collapse,collapse,hpx] at hc
    exact sub_left_injective (add_right_cancel hc)

theorem stellar_unused (hx : D.unused x) (hz : D.good z) (he : liftMap v z = (1,v x))
    {j : α} (hj : D.unused j) (hjx : j ≠ x) : (stellar hx hz he).unused j := by
  intro u hu
  change D.subdivided x z u at hu
  have h := hj _ hu.2.1
  rw [collapse_ne hjx,hj _ hz,mul_zero,add_zero] at h
  exact h

theorem stellar_old (hx : D.unused x) (hz : D.good z) (he : liftMap v z = (1,v x))
    {p : α → ℝ} (hp : D.good p) (hm : ∃ i, 0 < z i ∧ p i = 0) :
    (stellar hx hz he).good p := by
  exact ⟨D.nonneg hp,by simpa [collapse,hx _ hp] using hp,hm⟩

theorem stellar_double (hx : D.unused x) (hz : D.good z) (he : liftMap v z = (1,v x)) :
    (stellar hx hz he).good (ray x + ray x) := by
  have hzx := hx _ hz
  have he' : collapse x z (ray x + ray x) = (2 : ℝ) • z := by
    rw [collapse,show (ray x + ray x) x = (2 : ℝ) by norm_num [ray],two_smul,sub_self,zero_add]
  refine ⟨add_nonneg (ray_nn _) (ray_nn _),?_,?_⟩
  · rw [he']
    exact D.face hz (smul_nonneg zero_le_two (D.nonneg hz)) (fun i hi => by simp [hi])
  by_contra! h
  have hz' : ∑ i, z i = 0 := sum_eq_zero fun i _ =>
    le_antisymm (not_lt.mp fun hi => by
      have hi' : i ≠ x := fun e => hi.ne' (e.symm ▸ hzx)
      exact h _ hi (by simp [ray,hi'])) (D.nonneg hz i)
  exact zero_ne_one (hz'.symm.trans (congrArg Prod.fst he))

theorem stellar_edge (hinj : Function.Injective v) (hx : D.unused x)
    (hz : D.good z) (he : liftMap v z = (1,v x))
    {p : α → ℝ} (hp : D.good p) (hs : ∀ i, p i = 0 → z i = 0) {i : α} (hi : 0 < p i) :
    (stellar hx hz he).good (ray x + ray i) := by
  have hix : i ≠ x := fun e => hi.ne' (e.symm ▸ hx _ hp)
  have he' : collapse x z (ray x + ray i) = ray i + z := by
    rw [collapse,show (ray x + ray i) x = (1 : ℝ) by simp [ray,hix.symm],
      one_smul,add_sub_cancel_left,one_smul]
  refine ⟨add_nonneg (ray_nn _) (ray_nn _),?_,?_⟩
  · rw [he']
    refine D.face hp (add_nonneg (ray_nn _) (D.nonneg hz)) ?_
    intro j hj
    have hji : j ≠ i := fun e => hi.ne' (e ▸ hj)
    simp [ray,hji,hs j hj]
  obtain ⟨j,hj,hji⟩ := D.two_rays hinj hx hz he i
  have hjx : j ≠ x := fun e => hj.ne' (e.symm ▸ hx _ hz)
  exact ⟨j,hj,by simp [ray,hji,hjx]⟩

end Subdivision

end AlgebraicLifting.HStar
