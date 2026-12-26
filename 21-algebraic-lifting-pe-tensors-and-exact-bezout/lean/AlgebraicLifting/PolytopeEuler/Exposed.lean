import AlgebraicLifting.PolytopeEuler.Second

/-! Intrinsic formulation using Mathlib exposed faces.
All counts and the h-vector are independent of the generating list. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.PolytopeEuler

open Module Finset Filter Topology

open scoped Classical Pointwise
open Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {P F : Set E} {s t : Finset E}

def count (P : Set E) (k : ℕ) :=
  {F : Set E | F.Nonempty ∧ IsExposed ℝ P F ∧ finrank ℝ (vectorSpan ℝ F) = k}.ncard

def polyH (P : Set E) (d : ℕ) :=
  hTerm d 0 + ∑ i ∈ range d, (count P i) • hTerm d (i+1)

def number (P : Set E) (d k : ℕ) := (polyH P d).coeff k

theorem exposed_hull (he : IsExposed ℝ (convexHull ℝ (s : Set E)) F) :
    convexHull ℝ ((s : Set E) ∩ F) = F := by
  have hc := he.convex (convex_convexHull _ _)
  refine Set.Subset.antisymm (convexHull_min Set.inter_subset_right hc) ?_
  have h := closure_convexHull_extremePoints (he.isCompact (s.finite_toSet.isCompact_convexHull ℝ)) hc
  conv => lhs; rw [← h]
  apply closure_minimal _ ((s.finite_toSet.inter_of_left _).isClosed_convexHull ℝ)
  exact convexHull_mono fun _ hx =>
    ⟨extremePoints_convexHull_subset (he.isExtreme.extremePoints_subset_extremePoints hx),
      extremePoints_subset hx⟩

theorem exposed_label (hn : F.Nonempty) (he : IsExposed ℝ (convexHull ℝ (s : Set E)) F) :
    ∃ t ∈ faces s, (t : Set E) = (s : Set E) ∩ F := by
  obtain ⟨u,hu⟩ := he hn
  refine ⟨winners s u.toLinearMap,mem_faces.mpr ⟨_,rfl⟩,?_⟩
  rw [hu]
  ext x
  constructor
  · intro hx
    obtain ⟨hx,hm⟩ := mem_winners.mp hx
    refine ⟨hx,subset_convexHull ℝ _ hx,fun y hy => ?_⟩
    exact convexHull_min (s := (s : Set E)) (fun _ h => hm _ h)
      (convex_halfSpace_le u.toLinearMap.isLinear (u x)) hy
  rintro ⟨hx,_,h⟩
  exact mem_winners.mpr ⟨hx,fun _ hy => h _ (subset_convexHull ℝ _ hy)⟩

theorem hull_dim (t : Finset E) :
    finrank ℝ (vectorSpan ℝ (convexHull ℝ (t : Set E))) = dim t := by
  rw [← direction_affineSpan,affineSpan_convexHull,direction_affineSpan,dim]

variable [FiniteDimensional ℝ E]

theorem label_exposed (ht : t ∈ faces s) :
    IsExposed ℝ (convexHull ℝ (s : Set E)) (convexHull ℝ (t : Set E)) ∧
    (t : Set E) = (s : Set E) ∩ convexHull ℝ (t : Set E) := by
  obtain ⟨u,he⟩ := generated_exposed ht
  let F := {x ∈ convexHull ℝ (s : Set E) | ∀ y ∈ convexHull ℝ (s : Set E), u y ≤ u x}
  have hf : IsExposed ℝ (convexHull ℝ (s : Set E)) F := fun _ =>
    ⟨LinearMap.toContinuousLinearMap u,rfl⟩
  have hm : convexHull ℝ (t : Set E) = F := by rw [he]; exact exposed_hull hf
  rw [hm]
  exact ⟨hf,he⟩

theorem count_eq (hs : s.Nonempty) (k : ℕ) : count (convexHull ℝ (s : Set E)) k = f s k := by
  symm
  change (layer s k).card = _
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun t _ => convexHull ℝ (t : Set E)) ?_ ?_ ?_
  · intro t ht
    obtain ⟨ht,hd⟩ := mem_layer.mp ht
    exact ⟨(coe_nonempty.mpr (face_nonempty hs ht)).mono (subset_convexHull ℝ _),
      (label_exposed ht).1,(hull_dim _).trans hd⟩
  · intro a b ha hb e
    apply coe_inj.mp
    rw [(label_exposed (mem_layer.mp ha).1).2,e,← (label_exposed (mem_layer.mp hb).1).2]
  intro F hF
  obtain ⟨t,ht,he⟩ := exposed_label hF.1 hF.2.1
  have h : convexHull ℝ (t : Set E) = F := by rw [he,exposed_hull hF.2.1]
  exact ⟨t,mem_layer.mpr ⟨ht,by rw [← hull_dim,h,hF.2.2]⟩,h⟩

theorem extends_to_facet (hs : s.Nonempty) (ht : t ∈ (faces s).erase s) :
    ∃ a ∈ (faces s).erase s, t ⊆ a ∧ dim a + 1 = dim s := by
  obtain ⟨a,ha,hm⟩ := exists_max_image (((faces s).erase s).filter fun a => t ⊆ a) dim
    ⟨t,mem_filter.mpr ⟨ht,Subset.refl _⟩⟩
  obtain ⟨ha,hsub⟩ := mem_filter.mp ha
  have h₁ := dim_lt hs (mem_erase.mp ha).2 (mem_erase.mp ha).1
  refine ⟨a,ha,hsub,?_⟩
  by_contra he
  obtain ⟨b,hb,hne⟩ := intervening hs (mem_erase.mp ha).2 (by omega)
  obtain ⟨hb,hab⟩ := mem_cofaces.mp hb
  have h := hm b (mem_filter.mpr ⟨mem_erase.mpr ⟨hne,hb⟩,Subset.trans hsub hab.1⟩)
  exact h.not_gt (dim_strict hs (mem_erase.mp ha).2 (face_sub hb) hab)

/-- Only the facets must be simplices. -/
def SimplexFacets (P : Set E) : Prop :=
  ∀ F, IsExposed ℝ P F → F.Nonempty →
    finrank ℝ (vectorSpan ℝ F) + 1 = finrank ℝ E →
      AffineIndepOn ℝ id (P.extremePoints ℝ ∩ F)

theorem simplicial_of_facets (hs : (interior (convexHull ℝ (s : Set E))).Nonempty)
    (hv : (s : Set E) = (convexHull ℝ (s : Set E)).extremePoints ℝ)
    (hc : SimplexFacets (convexHull ℝ (s : Set E))) : Simplicial s := by
  refine ⟨reduced_of_vertices hv (convex_convexHull _ _),fun t ht => ?_⟩
  have hn := nonempty_of_full hs
  have ht' := face_nonempty hn (mem_erase.mp ht).2
  obtain ⟨a,ha,hsub,he⟩ := extends_to_facet hn ht
  have h := (mem_erase.mp ha).2
  have hf := hc _ (label_exposed h).1
    ((coe_nonempty.mpr (face_nonempty hn h)).mono (subset_convexHull ℝ _))
    (by rw [hull_dim,he,dim_full hs])
  rw [← hv,← (label_exposed h).2] at hf
  have ht'' : AffineIndepOn ℝ id (t : Set E) := hf.mono hsub
  have hr := ht''.finrank_vectorSpan t.finite_toSet (coe_nonempty.mpr ht')
  rw [Set.ncard_coe_finset] at hr
  rw [dim,hr,Nat.sub_add_cancel (card_pos.mpr ht')]

theorem intrinsic_h (hs : s.Nonempty) (hc : Simplicial s) :
    polyH (convexHull ℝ (s : Set E)) (dim s) = hPoly s := by
  rw [polyH,h_from_f hs hc]
  simp_rw [count_eq hs]

theorem euler_intrinsic
    (hp : ∃ t : Finset E, P = convexHull ℝ (t : Set E)) (hn : P.Nonempty) :
    let r := finrank ℝ (vectorSpan ℝ P)
    ∑ i ∈ range r, (-1 : ℤ) ^ i * count P i = 1 - (-1 : ℤ) ^ r := by
  obtain ⟨t,rfl⟩ := hp
  have ht : t.Nonempty := coe_nonempty.mp (convexHull_nonempty_iff.mp hn)
  simp only [count_eq ht,hull_dim]
  exact euler_by_rank ht

theorem euler_space {Q : Set (Fin 3 → ℝ)}
    (hp : ∃ t : Finset (Fin 3 → ℝ), Q = convexHull ℝ (t : Set (Fin 3 → ℝ)))
    (hi : (interior Q).Nonempty) :
    (count Q 0 : ℤ) - count Q 1 + count Q 2 = 2 ∧
      3 * count Q 2 ≤ 2 * count Q 1 ∧ 3 * count Q 0 ≤ 2 * count Q 1 ∧
      count Q 2 + 4 ≤ 2 * count Q 0 ∧ count Q 0 + 4 ≤ 2 * count Q 2 := by
  obtain ⟨s,_,he,h⟩ := euler_polytope hp hi
  rw [he] at hi ⊢
  simp only [count_eq (nonempty_of_full hi)]
  exact h

theorem simplicial_space {d : ℕ} {Q : Set (Fin d → ℝ)}
    (hp : ∃ t : Finset (Fin d → ℝ), Q = convexHull ℝ (t : Set (Fin d → ℝ)))
    (hi : (interior Q).Nonempty) (hc : SimplexFacets Q) :
    (∀ i ≤ d, number Q d i = number Q d (d-i)) ∧
    (∀ i, 1 ≤ i → i < d → number Q d 1 ≤ number Q d i) ∧
    (d ≤ 5 → ∀ i < d/2, number Q d i ≤ number Q d (i+1)) := by
  obtain ⟨s,he,rfl,_⟩ := vertices_exist hp
  have hs := simplicial_of_facets hi he hc
  have h := intrinsic_h (nonempty_of_full hi) hs
  rw [dim_full hi,finrank_pi,Fintype.card_fin] at h
  simp only [number,h]
  exact ⟨fun _ h' => dehn_sommerville hs hi h',fun _ hl hu => middle_bound hs hi hl hu,
    fun hd _ hk => increasing_through_five hs hi hd hk⟩

open AlgebraicLifting.LogConcave LogConcave.Fan HStar HStar.Cap
open scoped QuotientGroup

set_option maxHeartbeats 700000 in
/-- The support algebra, its grading and all multiplication maps exist for
every positive-dimensional simplicial polytope. Only the final implication
about the Hilbert function of its quotient needs strong Lefschetz. -/
theorem stanley_reduction {d : ℕ} {A : Finset (Fin d → ℝ)} (hc : Simplicial A)
    (hi : (interior (convexHull ℝ (A : Set (Fin d → ℝ)))).Nonempty) (hd : 0 < d) :
    ∃ (o : Fin d → ℝ) (_ : Star.Context A o) (B : Star.TopFan A o)
        (p : ChamberPolar B.D) (q : U d) (hq : Star.Direction B q),
      (∀ I ⊆ Star.slots d, (finrank ℝ (rowSpace p I q) : ℤ) = h A I.card) ∧
      (Star.StrongLefschetz p hq →
        (∀ k < d/2, h A k ≤ h A (k+1)) ∧
        ∀ I J : Finset (Idx d), ∀ (e : I ⊆ J) (e' : J ⊆ Star.slots d), J.card = I.card + 1 →
          J.card ≤ d/2 →
          g A J.card =
            (finrank ℝ (rowSpace p J q ⧸ LinearMap.range (Star.multiply p hq e e')) : ℤ)) := by
  obtain ⟨o,ho⟩ := hi
  have c : Star.Context A o := ⟨hc,ho,hd⟩
  obtain ⟨B⟩ := c.exists_cap
  obtain ⟨p⟩ := chamberPolar B.D ⟨_,B.mem⟩
  obtain ⟨q,_,hq,_⟩ := Star.directions c B
  exact ⟨o,c,B,p,q,hq,fun _ he => Star.hilbert_function c hq he p,
    fun hl => ⟨fun _ he => Star.lefschetz_reduction c p hq hl he,
      fun _ _ => Star.g_quotient c p hq hl⟩⟩

end AlgebraicLifting.PolytopeEuler

