import AlgebraicLifting.PolytopeEuler.Lattice

/-! Identifying the labels with exposed faces and passing to the canonical
vertex set. The generating point set can contain redundant points. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.PolytopeEuler

open Module Finset Filter Topology

open scoped Classical Pointwise

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {s t : Finset E} {x : E} {P : Set E}

def Reduced (s : Finset E) := ∀ x ∈ s, ({x} : Finset E) ∈ faces s

theorem Reduced.face (hs : Reduced s) (ht : t ∈ faces s) : Reduced t :=
  fun _ hx => (face_interval ht).mpr ⟨hs _ (face_sub ht hx),singleton_subset_iff.mpr hx⟩

theorem generated_exposed (ht : t ∈ faces s) :
    ∃ u : Dual ℝ E, (t : Set E) = (s : Set E) ∩
      {x ∈ convexHull ℝ (s : Set E) | ∀ y ∈ convexHull ℝ (s : Set E), u y ≤ u x} := by
  obtain ⟨u,rfl⟩ := mem_faces.mp ht
  refine ⟨u,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨hx,hm⟩ := mem_winners.mp hx
    refine ⟨hx,subset_convexHull ℝ _ hx,fun y hy => ?_⟩
    exact convexHull_min (s := (s : Set E)) (fun _ h => hm _ h)
      (convex_halfSpace_le u.isLinear (u x)) hy
  rintro ⟨hx,_,h⟩
  exact mem_winners.mpr ⟨hx,fun _ hy => h _ (subset_convexHull ℝ _ hy)⟩

theorem nonempty_of_full (hi : (interior (convexHull ℝ (s : Set E))).Nonempty) :
    s.Nonempty := by
  by_contra he
  rw [not_nonempty_iff_eq_empty.mp he,coe_empty,convexHull_empty,interior_empty] at hi
  exact Set.not_nonempty_empty hi

theorem reduced_of_vertices (he : (s : Set E) = P.extremePoints ℝ) (hc : Convex ℝ P) :
    Reduced s := by
  intro x hx
  have hx' : x ∈ P.extremePoints ℝ := he ▸ (show x ∈ (s : Set E) from hx)
  have hd : x ∉ convexHull ℝ ((s.erase x : Finset E) : Set E) := by
    rw [coe_erase,he]
    exact fun h => (hc.mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp hx').2
      (convexHull_mono (Set.sdiff_subset_sdiff_left extremePoints_subset) h)
  obtain ⟨u,c,hu,hc⟩ := geometric_hahn_banach_closed_point (convex_convexHull _ _)
    ((s.erase x).finite_toSet.isClosed_convexHull ℝ) hd
  refine mem_faces.mpr ⟨u.toLinearMap,
    (winners_iff (singleton_subset_iff.mpr hx) (mem_singleton_self _)).mpr ⟨?_,?_⟩⟩
  · intro y hy
    rw [mem_singleton.mp hy]
  intro y hy
  exact (hu _ (subset_convexHull ℝ _ (show y ∈ s.erase x from mem_erase.mpr
    ⟨fun he => (mem_sdiff.mp hy).2 (mem_singleton.mpr he),(mem_sdiff.mp hy).1⟩))).trans hc

theorem vertices_exist (hP : ∃ t : Finset E, P = convexHull ℝ (t : Set E)) :
    ∃ s : Finset E, (s : Set E) = P.extremePoints ℝ ∧ P = convexHull ℝ (s : Set E) ∧ Reduced s := by
  obtain ⟨t,rfl⟩ := hP
  have h := t.finite_toSet.subset (extremePoints_convexHull_subset (𝕜 := ℝ))
  have hc := convex_convexHull ℝ (t : Set E)
  refine ⟨h.toFinset,h.coe_toFinset,?_,reduced_of_vertices h.coe_toFinset hc⟩
  have he := closure_convexHull_extremePoints (t.finite_toSet.isCompact_convexHull ℝ) hc
  rw [(h.isClosed_convexHull ℝ).closure_eq] at he
  rw [h.coe_toFinset,he]

variable [FiniteDimensional ℝ E]

theorem dim_full (hi : (interior (convexHull ℝ (s : Set E))).Nonempty) :
    dim s = finrank ℝ E := by
  have he := (convex_convexHull ℝ _).interior_nonempty_iff_affineSpan_eq_top.mp hi
  rw [affineSpan_convexHull] at he
  rw [dim,← direction_affineSpan,he,AffineSubspace.direction_top,finrank_top]

theorem zero_dim (hs : s.Nonempty) (ht : dim s = 0) : ∃ x, s = {x} := by
  obtain ⟨x,hx⟩ := hs
  refine ⟨x,Subset.antisymm (fun y hy => mem_singleton.mpr ?_) (singleton_subset_iff.mpr hx)⟩
  have h : y - x ∈ vectorSpan ℝ (s : Set E) := vsub_mem_vectorSpan ℝ hy hx
  rw [Submodule.finrank_eq_zero.mp ht,Submodule.mem_bot,sub_eq_zero] at h
  exact h

theorem vertex_count (hs : s.Nonempty) (h : Reduced s) : f s 0 = s.card := by
  refine Eq.symm (card_bij (fun x _ => ({x} : Finset E)) (fun x hx =>
    mem_layer.mpr ⟨h _ hx,dim_singleton x⟩) (fun _ _ _ _ e => singleton_injective e) ?_)
  intro a ha
  obtain ⟨ha,hd⟩ := mem_layer.mp ha
  obtain ⟨x,rfl⟩ := zero_dim (face_nonempty hs ha) hd
  exact ⟨_,face_sub ha (mem_singleton_self x),rfl⟩

theorem edge_vertices (hs : s.Nonempty) (hd : dim s = 1) : f s 0 = 2 := by
  have he := euler_by_rank hs
  rw [hd] at he
  norm_num at he
  exact_mod_cast he

theorem polygon_edges (hs : s.Nonempty) (hd : dim s = 2) : f s 1 = f s 0 := by
  have he := euler_by_rank hs
  rw [hd] at he
  norm_num [sum_range_succ] at he
  omega

theorem polygon_min (hs : s.Nonempty) (h : Reduced s) (hd : dim s = 2) : 3 ≤ f s 1 := by
  rw [polygon_edges hs hd,vertex_count hs h]
  have := dim_card hs
  omega

end AlgebraicLifting.PolytopeEuler

