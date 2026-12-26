import AlgebraicLifting.Ehrhart.Cells

/-! Homogenized cones over finite convex hulls and the opposite displacements
for closed and interior lattice counts. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Ehrhart
open Finset Filter Topology
open scoped Pointwise

variable {α ι : Type} [Fintype α]

abbrev Space (ι : Type) := ℝ × (ι → ℝ)

def liftMap (v : α → ι → ℝ) : (α → ℝ) →ₗ[ℝ] Space ι where
  toFun z := (∑ i, z i, ∑ i, z i • v i)
  map_add' z w := by simp [add_smul,sum_add_distrib]
  map_smul' t z := by simp [Finset.smul_sum,Finset.mul_sum,smul_smul]

variable (v : α → ι → ℝ)

theorem compact_lifts (b : Space ι) :
    IsCompact {z : α → ℝ | 0 ≤ z ∧ liftMap v z = b} := by
  apply (isCompact_Icc (a := (0 : α → ℝ)) (b := fun _ => b.1)).of_isClosed_subset
  · exact isClosed_Ici.inter (isClosed_eq (liftMap v).continuous_of_finiteDimensional continuous_const)
  rintro z ⟨hz,rfl⟩
  exact ⟨hz,fun i => single_le_sum (f := z) (fun j _ => hz j) (mem_univ i)⟩

variable [Fintype ι]

theorem lift_hull (x : ι → ℝ) :
    (1,x) ∈ cone (liftMap v) ↔ x ∈ convexHull ℝ (Set.range v) := by
  classical
  constructor
  · rintro ⟨z,hz,he⟩
    exact mem_convexHull_of_exists_fintype z v hz (congrArg Prod.fst he)
      (Set.mem_range_self) (congrArg Prod.snd he)
  rw [convexHull_range_eq_exists_affineCombination]
  rintro ⟨s,z,hz,he,rfl⟩
  refine ⟨(fun i => if i ∈ s then z i else 0),?_,?_⟩
  · intro i
    by_cases h : i ∈ s
    · simpa only [h,↓reduceIte,Pi.zero_apply] using hz i h
    simp [h]
  apply Prod.ext
  · exact (Fintype.sum_extend_by_zero s z).trans he
  change (∑ i, (if i ∈ s then z i else 0) • v i) = _
  simpa only [ite_smul,zero_smul,affineCombination_eq_linear_combination s _ _ he] using
    Fintype.sum_extend_by_zero s (fun i => z i • v i)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A : (α → ℝ) →ₗ[ℝ] E}

omit [Fintype α] in
theorem cone_add : cone A + cone A ⊆ cone A := by
  rintro _ ⟨_,⟨z,hz,rfl⟩,_,⟨w,hw,rfl⟩,rfl⟩
  exact ⟨z+w,add_nonneg hz hw,map_add _ _ _⟩

omit [Fintype α] in
theorem cone_smul {t : ℝ} (ht : 0 ≤ t) : t • cone A ⊆ cone A := by
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  exact ⟨t • z,fun i => mul_nonneg ht (hz i),map_smul _ _ _⟩

theorem cone_point {t : ℝ} (ht : 0 < t) (x : ι → ℝ) :
    (t,x) ∈ cone (liftMap v) ↔ x ∈ t • convexHull ℝ (Set.range v) := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne',← lift_hull]
  constructor
  · intro h
    simpa [Prod.smul_mk,ht.ne'] using cone_smul (inv_pos.mpr ht).le
      (Set.smul_mem_smul_set h : t⁻¹ • (t,x) ∈ t⁻¹ • cone (liftMap v))
  intro h
  simpa [Prod.smul_mk,smul_inv_smul₀ ht.ne'] using cone_smul ht.le
    (Set.smul_mem_smul_set h : t • ((1 : ℝ),t⁻¹ • x) ∈ t • cone (liftMap v))

theorem cone_slice {t : ℝ} (ht : 0 ≤ t) (hn : (Set.range v).Nonempty) (x : ι → ℝ) :
    (t,x) ∈ cone (liftMap v) ↔ x ∈ t • convexHull ℝ (Set.range v) := by
  rcases ht.eq_or_lt with rfl | h
  · constructor
    · rintro ⟨z,hz,he⟩
      have hsum : ∑ i, z i = 0 := congrArg Prod.fst he
      have hz' : z = 0 := funext fun i => le_antisymm
        ((single_le_sum (f := z) (fun j _ => hz j) (mem_univ i)).trans hsum.le) (hz i)
      rw [hz',map_zero] at he
      obtain ⟨y,hy⟩ := hn
      exact Set.mem_smul_set.mpr ⟨y,subset_convexHull ℝ _ hy,by rw [zero_smul]; exact congrArg Prod.snd he⟩
    rintro ⟨y,_,rfl⟩
    exact ⟨0,le_rfl,by simp; rfl⟩
  exact cone_point v h x

theorem cone_open_slice {t : ℝ} (ht : 0 < t) (x : ι → ℝ) :
    (t,x) ∈ interior (cone (liftMap v)) ↔ x ∈ t • interior (convexHull ℝ (Set.range v)) := by
  constructor
  · intro h
    rw [← interior_smul₀ ht.ne',mem_interior_iff_mem_nhds]
    have hc : Continuous (fun y : ι → ℝ => (t,y)) := continuous_const.prodMk continuous_id
    exact ((hc.tendsto x).eventually (mem_interior_iff_mem_nhds.mp h)).mono
      fun y hy => (cone_point v ht y).mp hy
  intro h
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne',mem_interior_iff_mem_nhds] at h
  have hc : ContinuousAt (fun y : Space ι => y.1⁻¹ • y.2) (t,x) :=
    (continuous_fst.continuousAt.inv₀ ht.ne').smul continuous_snd.continuousAt
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hc.eventually h,(continuous_fst.tendsto (t,x)).eventually (lt_mem_nhds ht)]
    with y hy hp
  exact (cone_point v hp y.2).mpr ((Set.mem_smul_set_iff_inv_smul_mem₀ hp.ne' _ _).mpr hy)

omit [Fintype α] in
theorem cone_interior_add {q x : E} (hq : q ∈ interior (cone A)) (hx : x ∈ cone A)
    {r : ℝ} (hr : 0 < r) : x + r • q ∈ interior (cone A) := by
  have h : r • q ∈ interior (cone A) := by
    apply interior_mono (cone_smul hr.le)
    rw [interior_smul₀ hr.ne']
    exact Set.smul_mem_smul_set hq
  exact interior_mono cone_add (subset_interior_add_right (Set.add_mem_add hx h))

variable [LinearOrder α]
variable {q : E} (hc : ∀ b, IsCompact {z : α → ℝ | 0 ≤ z ∧ A z = b})
    (hq : q ∈ interior (cone A)) (hg : transverse A q)

include hc hq hg in
theorem closed_partition (x : E) : x ∈ cone A ↔ ∃ c : Cells A, occupies c q x := by
  constructor
  · intro h
    apply (cell_partition hc hg x).mp
    apply Filter.Eventually.frequently
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact interior_subset (cone_interior_add hq h hr)
  rintro ⟨c,hc'⟩
  exact ⟨extend _ (coords c x), extend_nonneg _ (fun i => (hc' i).1), (coords c).symm_apply_apply _⟩

include hc hq hg in
theorem interior_partition (x : E) : x ∈ interior (cone A) ↔ ∃ c : Cells A, occupies c (-q) x := by
  rw [← cell_partition hc hg.neg]
  constructor
  · intro h
    have ht : Tendsto (fun r : ℝ => x + r • (-q)) (𝓝[>] 0) (𝓝 x) := by
      simpa using ((show Continuous (fun r : ℝ => x + r • (-q)) by fun_prop).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
    exact (ht.eventually (mem_interior_iff_mem_nhds.mp h)).frequently
  intro h
  obtain ⟨r,hr,hp⟩ := (h.and_eventually self_mem_nhdsWithin).exists
  simpa [smul_neg] using cone_interior_add hq hr hp

end AlgebraicLifting.Ehrhart
