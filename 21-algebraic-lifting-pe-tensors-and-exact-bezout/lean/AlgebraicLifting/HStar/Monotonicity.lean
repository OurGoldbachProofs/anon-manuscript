import AlgebraicLifting.HStar.Restriction

/-! Stanley monotonicity for nested lattice polytopes of equal affine dimension. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStar
open Ehrhart MixedVolume Finset Polynomial
open scoped Pointwise

open Module

variable {ι J : Type} [Fintype ι] [Fintype J] {P Q : Set (ι → ℝ)}

theorem ambient_monotone (hp : IntegralHull P) (hq : IntegralHull Q) (h : P ⊆ Q)
    (hi : (interior P).Nonempty) (i : ℕ) : (hStar P).coeff i ≤ (hStar Q).coeff i := by
  classical
  obtain ⟨V,hv,rfl⟩ := hp
  obtain ⟨W,hw,rfl⟩ := hq
  let U := V ∪ W
  let _ : Fintype U := (hv.union hw).fintype
  let priorityKey (x : U) := toLex (decide (x.val ∈ V),Fintype.equivFin U x)
  let _ : LinearOrder U := LinearOrder.lift' priorityKey (by
    intro a b he
    exact (Fintype.equivFin U).injective (congrArg Prod.snd (toLex.injective he)))
  let s : Finset U := univ.filter (fun x => x.val ∈ V)
  have hs : priority s := by
    intro a ha b hb
    simp only [s,mem_filter,mem_univ,true_and] at ha hb
    change priorityKey a < priorityKey b
    apply Prod.Lex.left
    simp [ha,hb]
  have hv' : Set.range (fun x : s => embedZ x.val.val) = embedZ '' V := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨_,(mem_filter.mp x.property).2,rfl⟩
    rintro ⟨z,hz,rfl⟩
    exact ⟨⟨⟨z,.inl hz⟩,mem_filter.mpr ⟨mem_univ _,hz⟩⟩,rfl⟩
  have hw' : convexHull ℝ (Set.range (embedZ ∘ (fun x : U => x.val))) =
      convexHull ℝ (embedZ '' W) := by
    rw [show Set.range (embedZ ∘ (fun x : U => x.val)) = embedZ '' U from
      (Set.image_eq_range _ _).symm,show U = V ∪ W from rfl,Set.image_union]
    apply Set.Subset.antisymm
    · apply convexHull_min _ (convex_convexHull _ _)
      exact Set.union_subset ((subset_convexHull ℝ _).trans h) (subset_convexHull ℝ _)
    exact convexHull_mono Set.subset_union_right
  have he := subset_monotone (fun x : U => x.val) hs (by rw [hv']; exact hi) i
  rw [hv',hw'] at he
  exact he

theorem same_counts {R : Set (J → ℝ)} (hp : IntegralHull P) (hr : IntegralHull R)
    (hn : P.Nonempty) (hn' : R.Nonempty) (he : ∀ t, count P t = count R t) :
    dim P = dim R ∧ hStar P = hStar R := by
  obtain ⟨p,hd,_,hc,_⟩ := hp.relative hn
  obtain ⟨r,hd',_,hc',_⟩ := hr.relative hn'
  have h : p = r := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono
    rintro _ ⟨t,rfl⟩
    exact (hc t).trans ((congrArg (Nat.cast (R := ℝ)) (he t)).trans (hc' t).symm)
  have he' : dim P = dim R := by rw [dim,dim,← hd,← hd',h]
  exact ⟨he',by simp only [hStar,series,he,he']⟩

theorem in_coordinates (hp : IntegralHull P) (hq : IntegralHull Q)
    (h : P ⊆ Q) (hn : P.Nonempty) (hd : dim P = dim Q)
    {a : ι → ℤ} (ha : embedZ a ∈ Q) (hc : Convex ℝ Q)
    [IsZLattice ℝ (induced (affineSpan ℝ Q).direction)]
    (b : Basis J ℤ (induced (affineSpan ℝ Q).direction)) (i : ℕ) :
    (hStar P).coeff i ≤ (hStar Q).coeff i := by
  have h₀ : embedZ a ∈ standardGrid ι := (mem_standardGrid _).mpr ⟨_,rfl⟩
  obtain ⟨R,L,hr,hne,hi,hL,hr',_⟩ :=
    affine_chart hq ⟨_,ha⟩ (subset_affineSpan _ _ ha) h₀ hc b
  let f := L.toAffineMap + AffineMap.const ℝ _ (embedZ a)
  have hfr : f '' R = Q := hr'
  have hf : Function.Injective f := fun _ _ hh => hi (add_right_cancel hh)
  have hm : P ⊆ Set.range f := h.trans (hfr ▸ Set.image_subset_range _ _)
  have hg : ∀ x, f x ∈ standardGrid ι → x ∈ standardGrid J := by
    intro x hx
    apply (hL x).mp
    change L x + embedZ a ∈ standardGrid ι at hx
    simpa using (standardGrid ι).sub_mem hx h₀
  let S := f ⁻¹' P
  have hs : IntegralHull S := affine_pullback f hf hg hm hp
  have hfs : f '' S = P := Set.image_preimage_eq_of_subset hm
  have hsn : S.Nonempty := Set.image_nonempty.mp (hfs.symm ▸ hn)
  have hsr : S ⊆ R := (Set.preimage_mono (f := f) h).trans (by
    rw [← hfr,Set.preimage_image_eq _ hf])
  have ht (T : Set (J → ℝ)) (htn : T.Nonempty) (t : ℕ) : count (f '' T) t = count T t := by
    rcases Nat.eq_zero_or_pos t with rfl|ht
    · rw [count_zero (htn.image f),count_zero htn]
    exact embed_count L hi hL h₀ T ht
  obtain ⟨hpd,hhp⟩ := same_counts hp hs hn hsn (fun t => by rw [← hfs]; exact ht _ hsn t)
  obtain ⟨hqd,hhq⟩ := same_counts hq hr ⟨_,ha⟩ (hne.mono interior_subset)
    (fun t => by rw [← hfr]; exact ht _ (hne.mono interior_subset) t)
  have hsc : Convex ℝ S := by obtain ⟨_,_,he⟩ := hs; rw [show S = _ from he]; exact convex_convexHull _ _
  have hrc : Convex ℝ R := by obtain ⟨_,_,he⟩ := hr; rw [he]; exact convex_convexHull _ _
  have hsi : (interior S).Nonempty := by
    rw [hsc.interior_nonempty_iff_affineSpan_eq_top,
      AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty _ _ _ hsn]
    apply Submodule.eq_of_le_of_finrank_eq le_top
    rw [finrank_top,Module.finrank_pi]
    exact hpd.symm.trans (hd.trans (hqd.trans (full_dim hrc hne)))
  rw [hhp,hhq]
  exact ambient_monotone hs hr hsr hsi i

/-- Equal dimensions suffice. No triangulation data or lattice basis is required. -/
theorem stanley_monotone (hp : IntegralHull P) (hq : IntegralHull Q)
    (h : P ⊆ Q) (hn : P.Nonempty) (hd : dim P = dim Q) (i : ℕ) :
    (hStar P).coeff i ≤ (hStar Q).coeff i := by
  obtain ⟨V,hV,rfl⟩ := hq
  obtain ⟨a,ha⟩ := Set.image_nonempty.mp (convexHull_nonempty_iff.mp (hn.mono h))
  let _ := integral_direction ha
  exact in_coordinates hp ⟨V,hV,rfl⟩ h hn hd
    (subset_convexHull ℝ _ (Set.mem_image_of_mem _ ha))
    (convex_convexHull _ _) (Free.chooseBasis ℤ _) i

end AlgebraicLifting.HStar
