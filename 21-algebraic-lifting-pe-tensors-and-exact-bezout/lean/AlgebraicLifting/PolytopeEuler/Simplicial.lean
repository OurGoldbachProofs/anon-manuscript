import AlgebraicLifting.PolytopeEuler.Three

/-! Under the simplicial hypothesis every subset of a proper face is a
face. We use the dimension drop on deleting one vertex at a time. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.PolytopeEuler

open Module Finset Filter Topology

open scoped Classical Pointwise

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {s t a : Finset E} {x : E}

/-- The boundary includes the empty face. -/
def boundary (s : Finset E) := insert ∅ ((faces s).erase s)

/-- The vertex list is irredundant and each proper face has the
cardinality of an affine basis of its affine span. -/
structure Simplicial (s : Finset E) : Prop where
  reduced : Reduced s
  simplex : ∀ t ∈ (faces s).erase s, t.card = dim t + 1

theorem boundary_sub (ht : t ∈ boundary s) : t ⊆ s := by
  rcases mem_insert.mp ht with rfl|h
  · exact empty_subset _
  exact face_sub (mem_erase.mp h).2

theorem empty_mem (s : Finset E) : ∅ ∈ boundary s := mem_insert_self _ _

variable [FiniteDimensional ℝ E]

theorem erase_simplex (he : s.card = dim s + 1) (hx : x ∈ s) (hn : (s.erase x).Nonempty) :
    s.erase x ∈ faces s := by
  have hd : dim (s.erase x) < dim s := by
    have h := dim_card hn
    rw [card_erase_of_mem hx] at h
    omega
  have h : ¬flat (s.erase x) ≤ flat s := by
    intro h
    have := Submodule.finrank_mono h
    have := rank_flat (s.erase x)
    have := rank_flat s
    omega
  obtain ⟨u,hu,hu'⟩ := Set.not_subset.mp (show ¬ (flat (s.erase x) : Set (Dual ℝ E)) ⊆ flat s from h)
  obtain ⟨y,hy⟩ := hn
  have hu₁ := (mem_flat hy).mp hu
  have hne : u x ≠ u y := by
    intro e
    apply hu'
    refine (mem_flat (mem_of_mem_erase hy)).mpr ?_
    intro z hz
    by_cases h : z = x
    · exact h ▸ e
    exact hu₁ _ (mem_erase.mpr ⟨h,hz⟩)
  have hz (z) (hz : z ∈ s \ s.erase x) : z = x :=
    Classical.byContradiction fun h => (mem_sdiff.mp hz).2 (mem_erase.mpr ⟨h,(mem_sdiff.mp hz).1⟩)
  rcases lt_or_gt_of_ne hne with h|h
  · exact mem_faces.mpr ⟨u,(winners_iff (erase_subset _ _) hy).mpr
      ⟨hu₁,fun _ h' => by rw [hz _ h']; exact h⟩⟩
  exact mem_faces.mpr ⟨-u,(winners_iff (erase_subset _ _) hy).mpr
    ⟨fun _ h' => congrArg Neg.neg (hu₁ _ h'),fun _ h' => by rw [hz _ h']; exact neg_lt_neg h⟩⟩

theorem Simplicial.down (h : Simplicial s) (ht : t ∈ boundary s) (ha : a ⊆ t) :
    a ∈ boundary s := by
  rcases a.eq_empty_or_nonempty with rfl|hn
  · exact empty_mem _
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    by_cases e : t ⊆ a
    · rwa [Subset.antisymm ha e]
    obtain ⟨x,hx,hx'⟩ := not_subset.mp e
    have ht' := (mem_insert.mp ht).resolve_left ((hn.mono ha).ne_empty)
    have hsub : a ⊆ t.erase x := fun y hy =>
      mem_erase.mpr ⟨fun h => hx' (h ▸ hy),ha hy⟩
    have hf := erase_simplex (h.simplex t ht') hx (hn.mono hsub)
    have hm := (face_interval (mem_erase.mp ht').2).mp hf
    refine ih _ (erase_ssubset hx) (mem_insert_of_mem (mem_erase.mpr ⟨?_,hm.1⟩)) hsub
    exact fun h' => (notMem_erase x t) (h'.symm ▸ face_sub (mem_erase.mp ht').2 hx)

theorem Simplicial.of_disjoint (h : Simplicial s) (hs : (interior (convexHull ℝ (s : Set E))).Nonempty)
    (ht : t ⊆ s) (hd : Disjoint (convexHull ℝ (t : Set E)) (interior (convexHull ℝ (s : Set E)))) :
    t ∈ boundary s := by
  rcases t.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · exact empty_mem _
  obtain ⟨u,r,hu,hr⟩ := geometric_hahn_banach_open (convex_convexHull ℝ _).interior
    isOpen_interior (convex_convexHull ℝ _) hd.symm
  have hcl := (convex_convexHull ℝ (s : Set E)).closure_interior_eq_closure_of_nonempty_interior hs
  have hb : closure (interior (convexHull ℝ (s : Set E))) ⊆ {z | u z ≤ r} :=
    closure_minimal (fun _ hz => (hu _ hz).le) (isClosed_le u.continuous continuous_const)
  rw [hcl] at hb
  have hle (y) (hy : y ∈ s) : u y ≤ r := hb (subset_closure (subset_convexHull ℝ _ hy))
  have hge (z) (hz : z ∈ t) : r ≤ u z := hr _ (subset_convexHull ℝ _ hz)
  have hsub : t ⊆ winners s u.toLinearMap := fun z hz =>
    mem_winners.mpr ⟨ht hz,fun y hy => (hle y hy).trans (hge z hz)⟩
  refine h.down (mem_insert_of_mem (mem_erase.mpr ⟨?_,mem_faces.mpr ⟨_,rfl⟩⟩)) hsub
  intro he
  obtain ⟨y,hy⟩ := hs
  apply (hu y hy).not_ge
  refine convexHull_min (s := (s : Set E)) ?_ (convex_halfSpace_ge u.toLinearMap.isLinear r)
    (interior_subset hy)
  intro z hz
  exact (hge x hx).trans ((mem_winners.mp (show z ∈ winners s u.toLinearMap from he.symm ▸ hz)).2
    _ (ht hx))

omit [FiniteDimensional ℝ E] in
theorem support_strict (ht : t ∈ boundary s) (ho : x ∈ interior (convexHull ℝ (s : Set E))) :
    ∃ u : Dual ℝ E, ∃ r, u x < r ∧ (∀ y ∈ t, u y = r) ∧ ∀ y ∈ s \ t, u y < r := by
  rcases mem_insert.mp ht with rfl|h
  · exact ⟨0,1,one_pos,fun _ hy => (notMem_empty _ hy).elim,fun _ _ => one_pos⟩
  obtain ⟨hne,hf⟩ := mem_erase.mp h
  obtain ⟨z,hz⟩ := face_nonempty (nonempty_of_full ⟨_,ho⟩) hf
  have ht' := face_sub hf
  obtain ⟨u,hu⟩ := mem_faces.mp hf
  obtain ⟨he,hl⟩ := (winners_iff ht' hz).mp hu
  refine ⟨u,u z,?_,he,hl⟩
  have hub (y) (hy : y ∈ convexHull ℝ (s : Set E)) : u y ≤ u z :=
    convexHull_min (s := (s : Set E))
      (fun _ h' => (mem_winners.mp (show z ∈ winners s u from hu.symm ▸ hz)).2 _ h')
      (convex_halfSpace_le u.isLinear _) hy
  have hb : ¬s ⊆ t := fun e => hne (Subset.antisymm ht' e)
  obtain ⟨w,hw,hwn⟩ := not_subset.mp hb
  have hlt := hl w (mem_sdiff.mpr ⟨hw,hwn⟩)
  have hc : Continuous (fun r : ℝ => x + r • (x-w)) := by fun_prop
  have hn : ∀ᶠ r in 𝓝[>] (0 : ℝ), x + r • (x-w) ∈ convexHull ℝ (s : Set E) :=
    hc.continuousWithinAt.preimage_mem_nhdsWithin (mem_interior_iff_mem_nhds.mp (by simpa))
  obtain ⟨r,hr,hr'⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and hn).exists
  have hu' := hub _ hr'
  rw [map_add,map_smul,smul_eq_mul,map_sub] at hu'
  by_contra! h'
  linarith [mul_pos hr (hlt.trans_le h' |> sub_pos.mpr)]

omit [FiniteDimensional ℝ E] in
theorem vertex_outside (hr : Reduced s) (hd : 0 < dim s) (hx : x ∈ s) :
    x ∉ interior (convexHull ℝ (s : Set E)) := by
  intro hi
  have hne : ({x} : Finset E) ≠ s := fun e => by rw [← e,dim_singleton] at hd; omega
  obtain ⟨_,_,h,he,_⟩ := support_strict
    (mem_insert_of_mem (mem_erase.mpr ⟨hne,hr _ hx⟩)) hi
  exact h.ne (he _ (mem_singleton_self x))

end AlgebraicLifting.PolytopeEuler

