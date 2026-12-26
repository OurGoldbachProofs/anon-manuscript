import AlgebraicLifting.HStar.Stanley

/-! An upper segment of the vertex order induces a subtriangulation on its convex hull. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStar
open Ehrhart MixedVolume Finset Polynomial
open scoped Pointwise

open Filter Topology
variable {α ι : Type} [LinearOrder α] [Fintype α] [Fintype ι]

section Linear
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : (α → ℝ) →ₗ[ℝ] E} {s : Finset α} {c : Cells A} {x q : E}

/-- All generators outside the smaller hull are minimized first. -/
def priority (s : Finset α) := ∀ i ∉ s, ∀ j ∈ s, i < j

omit [Fintype α] in
theorem restrict_support (hs : priority s) {z : c.val → ℝ} (hz : ∀ i, 0 < z i)
    (hx : A (extend c.val z) ∈ cone (A.comp (extend s))) : c.val ⊆ s := by
  obtain ⟨u,hu,he⟩ := hx
  let w := extend s u
  let y := extend c.val z
  by_contra h
  have hn := Finset.sdiff_nonempty.mpr h
  let i := (c.val \ s).min' hn
  obtain ⟨hi,hi'⟩ := mem_sdiff.mp ((c.val \ s).min'_mem hn)
  apply c.property.1 (w-y) (by rw [map_sub,show A w = A y from he,sub_self])
  · intro j hj
    rw [Pi.sub_apply,show y j = 0 from extend_zero _ _ _ hj,sub_zero]
    exact extend_nonneg _ hu _
  refine ⟨i,?_,?_⟩
  · rw [Pi.sub_apply,show w i = 0 from extend_zero _ _ _ hi',zero_sub]
    exact neg_lt_zero.mpr ((extend_pos_iff _ hz _).mpr hi)
  intro j hj
  have hjs : j ∉ s := fun hj' => hj.not_gt (hs i hi' j hj')
  have hjc : j ∉ c.val := fun hj' =>
    hj.not_ge ((c.val \ s).min'_le j (mem_sdiff.mpr ⟨hj',hjs⟩))
  rw [Pi.sub_apply,show y j = 0 from extend_zero _ _ _ hjc,
    show w j = 0 from extend_zero _ _ _ hjs,sub_zero]

theorem small_occupation (h : c.val ⊆ s) (ho : occupies c q x) :
    x ∈ cone (A.comp (extend s)) := by
  let y := extend c.val (coords c x)
  have hy : 0 ≤ y := extend_nonneg _ fun i => (ho i).1
  have he : extend s (fun i => y i) = y := by
    funext i
    by_cases hi : i ∈ s
    · exact extend_apply _ (fun j => y j) ⟨i,hi⟩
    rw [extend_zero _ _ _ hi]
    exact (extend_zero _ _ _ (mt (fun h' => h h') hi)).symm
  refine ⟨fun i => y i,fun i => hy i,?_⟩
  rw [LinearMap.comp_apply,he]
  exact (coords c).symm_apply_apply _

omit [Fintype α] in
theorem cone_subset (A : (α → ℝ) →ₗ[ℝ] E) (s : Finset α) :
    cone (A.comp (extend s)) ⊆ cone A := by
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨_,extend_nonneg _ hz,rfl⟩

theorem sub_partition (hc : ∀ b, IsCompact {z : α → ℝ | 0 ≤ z ∧ A z = b})
    (hs : priority s) (hq : q ∈ interior (cone (A.comp (extend s))))
    (hg : transverse A q) (x : E) :
    x ∈ cone (A.comp (extend s)) ↔ ∃ c : Cells A, c.val ⊆ s ∧ occupies c q x := by
  refine ⟨fun hx => ?_,fun ⟨_,h,ho⟩ => small_occupation h ho⟩
  have hm := cone_subset A s
  obtain ⟨c,ho⟩ := (closed_partition hc (interior_mono hm hq) hg x).mp (hm hx)
  obtain ⟨r,hr,hr'⟩ := (((occupies_iff _ _ _).mp ho).and self_mem_nhdsWithin).exists
  refine ⟨c,restrict_support hs hr ?_,ho⟩
  rw [← coords_symm,LinearEquiv.symm_apply_apply]
  exact interior_subset (cone_interior_add hq hx hr')

end Linear

omit [Fintype ι] in
theorem restricted_lift (w : α → ι → ℝ) (s : Finset α) :
    (liftMap w).comp (extend s) = liftMap (fun i : s => w i) := by
  apply LinearMap.ext
  intro z
  apply Prod.ext
  · change ∑ i, extend s z i = ∑ i, z i
    rw [← sum_subset (subset_univ s) (fun i _ hi => extend_zero _ _ _ hi),← sum_finset_coe]
    exact sum_congr rfl fun i _ => extend_apply _ _ _
  change ∑ i, extend s z i • w i = ∑ i, z i • w i
  rw [← sum_subset (subset_univ s) (fun i _ hi => by rw [extend_zero _ _ _ hi,zero_smul]),
    ← sum_finset_coe]
  exact sum_congr rfl fun i _ => by rw [extend_apply]

variable {v : α → ι → ℤ} {q : Space ι}

/-- Count a chosen part of the subdivision. -/
theorem sector_count (hg : transverse (liftMap (embedZ ∘ v)) q) (t : ℕ)
    (U : Finset (LCells v)) (P : Set (ι → ℝ)) (hP : ∀ z : ι → ℤ,
      embedZ z ∈ (t : ℝ) • P ↔ ∃ c ∈ U, occupies c q ((t : ℝ),embedZ z)) :
    count P t = ∑ c ∈ U, Nat.card ((frameOf c).Slice (coords c q) t) := by
  let T := fun c : U => (frameOf c.val).Slice (coords c.val q) t
  let _ : ∀ c, Finite (T c) := fun c => slice_finite hg c.val t
  have ht {y : Grid ι} (hy : y.1 = (t : ℤ)) : castGrid y = ((t : ℝ),embedZ y.2) :=
    Prod.ext (by change (y.1 : ℝ) = t; rw [hy,Int.cast_natCast]) rfl
  let f : (Σ c, T c) → {z : ι → ℤ // embedZ z ∈ (t : ℝ) • P} := fun ⟨c,y⟩ =>
    ⟨y.val.2,(hP _).mpr ⟨c.val,c.property,by rw [← ht y.property.1]; exact y.property.2⟩⟩
  rw [← sum_finset_coe]
  change _ = ∑ a : U, Nat.card (T a)
  rw [← Nat.card_sigma (β := T)]
  symm
  apply Nat.card_eq_of_bijective f
  constructor
  · rintro ⟨c,y⟩ ⟨d,z⟩ he
    have hyz : y.val = z.val :=
      Prod.ext (y.property.1.trans z.property.1.symm) (congrArg Subtype.val he)
    have ho : occupies c.val q (castGrid y.val) := y.property.2
    rw [hyz] at ho
    have hcd : c = d := Subtype.ext (ho.unique (d := d.val) z.property.2)
    subst d
    rw [show y = z from Subtype.ext hyz]
  rintro ⟨z,hz⟩
  obtain ⟨c,hc,ho⟩ := (hP _).mp hz
  exact ⟨⟨⟨c,hc⟩,⟨(t,z),rfl,by
    change occupies c q (castGrid ((t : ℤ),z))
    rw [ht rfl]
    exact ho⟩⟩,rfl⟩

theorem sector_polynomial (hg : transverse (liftMap (embedZ ∘ v)) q) (hp : 0 < q.1)
    (U : Finset (LCells v)) (P : Set (ι → ℝ)) (hd : dim P = Fintype.card ι)
    (hP : ∀ (t : ℕ) (z : ι → ℤ),
      embedZ z ∈ (t : ℝ) • P ↔ ∃ c ∈ U, occupies c q ((t : ℝ),embedZ z)) :
    hStar P = ∑ c ∈ U, (frameOf c).numerator (coords c q) := by
  apply identify hd _ (natDegree_sum_le_of_forall_le _ _
    (fun c _ => (frameOf c).numerator_degree (positive_coord hp c)))
  refine Eq.trans ?_ (aggregate hg U)
  congr 1
  ext t
  rw [series,PowerSeries.coeff_mk,sector_count hg t U P (hP t),Nat.cast_sum,map_sum]
  exact sum_congr rfl fun _ _ => by rw [localSeries,PowerSeries.coeff_mk]

theorem subset_monotone (v : α → ι → ℤ) {s : Finset α} (hs : priority s)
    (hi : (interior (convexHull ℝ (Set.range (fun i : s => embedZ (v i))))).Nonempty)
    (i : ℕ) : (hStar (convexHull ℝ (Set.range (fun i : s => embedZ (v i))))).coeff i ≤
    (hStar (convexHull ℝ (Set.range (embedZ ∘ v)))).coeff i := by
  classical
  let w := embedZ ∘ v
  let u (i : s) := w i
  have hn := convexHull_nonempty_iff.mp (hi.mono interior_subset)
  have hsub : Set.range u ⊆ Set.range w := by rintro _ ⟨x,rfl⟩; exact ⟨x,rfl⟩
  obtain ⟨q,hq,hg⟩ := exists_transverse (liftMap w) (cone_room u hi)
  rw [interior_inter] at hq
  have hp : 0 < q.1 := interior_subset hq.2
  have hq' : q ∈ interior (cone ((liftMap w).comp (extend s))) := by
    rw [restricted_lift]
    exact hq.1
  have hq'' := interior_mono (cone_subset (liftMap w) s) hq'
  have hfull := hi.mono (interior_mono (convexHull_mono hsub))
  have he := identify (full_dim (convex_convexHull _ _) hfull)
    (closed_series (v := v) hq'' hg (hn.mono hsub)) (tiles_degree hp)
  let U : Finset (LCells v) := univ.filter fun c => c.val ⊆ s
  have he' := sector_polynomial (v := v) hg hp U _ (full_dim (convex_convexHull _ _) hi)
    (fun t z => by
      have e := sub_partition (compact_lifts w) hs hq' hg ((t : ℝ),embedZ z)
      rw [restricted_lift,cone_slice u (Nat.cast_nonneg t) hn] at e
      simp only [U,mem_filter,mem_univ,true_and]
      exact e)
  change _ ≤ (hStar (convexHull ℝ (Set.range w))).coeff i
  rw [he,he',tiles,finsetSum_coeff,finsetSum_coeff]
  apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
  intro c _ _
  obtain ⟨_,hc⟩ := box_integral (frameOf c) (coords c q) i
  rw [hc]
  exact Nat.cast_nonneg _

end AlgebraicLifting.HStar
