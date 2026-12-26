import AlgebraicLifting.Ehrhart.Relative

/-! Half-open simplices and their disjoint unions.  At a negative argument
the facet conditions reverse, with overlaps counted by multiplicity. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Ehrhart
open Finset Filter Topology
open scoped Pointwise

open MixedVolume Polynomial
variable {ι α β : Type} [Fintype ι] [Fintype β]
namespace Frame

variable (F : Frame β ι) {v : β → ℝ}

def halfOpen (v : β → ℝ) :=
  {x : ι → ℝ | ∀ i, side (v i) (F.coord (1,x) i)}

theorem halfOpen_subset (v : β → ℝ) : F.halfOpen v ⊆ F.simplex := by
  intro x hx
  exact (F.simplex_mem x).mpr fun i => (hx i).1

omit [Fintype ι] in
theorem halfOpen_count (v : β → ℝ) {t : ℕ} (ht : 0 < t) :
    Nat.card (F.Slice v t) = count (F.halfOpen v) t := by
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  apply F.slice_count
  intro z
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht'.ne']
  change (∀ i, side (v i) (F.coord (1,(t : ℝ)⁻¹ • embedZ z) i)) ↔ _
  rw [show ((1 : ℝ),(t : ℝ)⁻¹ • embedZ z) =
      (t : ℝ)⁻¹ • ((t : ℝ),embedZ z) from Prod.ext (inv_mul_cancel₀ ht'.ne').symm rfl,map_smul]
  apply forall_congr'
  intro i
  simp only [Pi.smul_apply,smul_eq_mul,side,mul_nonneg_iff_of_pos_left (inv_pos.mpr ht'),
    mul_eq_zero,inv_ne_zero ht'.ne',false_or]

theorem halfOpen_eval (hv : ∀ i, v i ≠ 0) {t : ℕ} (ht : 0 < t) :
    (F.poly v).eval (t : ℝ) = count (F.halfOpen v) t ∧
      (F.poly v).eval (-(t : ℝ)) = (-1 : ℝ)^Fintype.card ι * count (F.halfOpen (-v)) t := by
  rw [← F.halfOpen_count v ht,← F.halfOpen_count (-v) ht,F.eval_negative hv ht]
  refine ⟨?_,rfl⟩
  rw [Frame.poly,eval_finsetSum,F.slice_card hv,Nat.cast_sum]
  apply sum_congr rfl
  intro y _
  have h := F.box_nonneg (F.opposite v y)
  rw [F.opposite_height] at h
  exact shell_eval F.size (by omega)
end Frame

variable [Fintype α]

theorem count_disjoint {S : α → Set (ι → ℝ)} (hd : Set.univ.PairwiseDisjoint S)
    (hb : ∀ i, ∃ T, S i ⊆ T ∧ IsCompact T) {t : ℕ} (ht : 0 < t) :
    count (⋃ i, S i) t = ∑ i, count (S i) t := by
  have ht' : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  let T := fun i => {z : ι → ℤ // embedZ z ∈ (t : ℝ) • S i}
  have hf (i : α) : Finite (T i) := by
    obtain ⟨U,hu,hc⟩ := hb i
    have he : IsClosedEmbedding (embedZ (ι := ι)) :=
      IsClosedEmbedding.piMap (fun _ : ι => Real.isClosedEmbedding_intCast)
    exact ((he.isCompact_preimage (hc.smul (t : ℝ))).finite_of_discrete.subset
      (Set.preimage_mono (Set.smul_set_mono hu))).to_subtype
  let f : (Σ i, T i) → {z : ι → ℤ // embedZ z ∈ (t : ℝ) • ⋃ i, S i} := fun ⟨i,z⟩ =>
    ⟨z.val,by rw [Set.smul_set_iUnion]; exact Set.mem_iUnion.mpr ⟨i,z.property⟩⟩
  unfold count
  rw [← Nat.card_sigma (β := T)]
  symm
  apply Nat.card_eq_of_bijective f
  constructor
  · rintro ⟨i,x⟩ ⟨j,y⟩ h
    have he : x.val = y.val := congrArg Subtype.val h
    have hx := (Set.mem_smul_set_iff_inv_smul_mem₀ ht' _ _).mp x.property
    have hy := (Set.mem_smul_set_iff_inv_smul_mem₀ ht' _ _).mp y.property
    rw [he] at hx
    have hij := Set.pairwiseDisjoint_iff.mp hd (Set.mem_univ i) (Set.mem_univ j) ⟨_,hx,hy⟩
    subst j
    rw [show x = y from Subtype.ext he]
  rintro ⟨z,hz⟩
  rw [Set.smul_set_iUnion] at hz
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
  exact ⟨⟨i,⟨z,hi⟩⟩,rfl⟩

/-- Positive dilations are essential here. Dilation by zero collapses
all nonempty pieces to the same point. -/
theorem halfOpen_union (F : α → Frame β ι) (v : α → β → ℝ)
    (hv : ∀ j i, v j i ≠ 0)
    (hd : Set.univ.PairwiseDisjoint (fun j => (F j).halfOpen (v j))) :
    let p := ∑ j, (F j).poly (v j)
    p.natDegree ≤ Fintype.card ι ∧ ∀ t : ℕ, 0 < t →
      p.eval (t : ℝ) = count (⋃ j, (F j).halfOpen (v j)) t ∧
      p.eval (-(t : ℝ)) = (-1 : ℝ)^Fintype.card ι *
        ∑ j, (count ((F j).halfOpen (-v j)) t : ℝ) := by
  refine ⟨natDegree_sum_le_of_forall_le _ _ (fun _ _ => Frame.poly_degree _ _),?_⟩
  intro t ht
  rw [count_disjoint hd (fun i => ⟨_,(F i).halfOpen_subset _,(F i).compact⟩) ht,
    Nat.cast_sum,eval_finsetSum,eval_finsetSum,mul_sum]
  exact ⟨sum_congr rfl (fun i _ => ((F i).halfOpen_eval (hv i) ht).1),
    sum_congr rfl (fun i _ => ((F i).halfOpen_eval (hv i) ht).2)⟩

/-- Barycentric definition for a simplex in any affine span, including a point.
Positive signs retain zero coordinates. Negative signs delete those facets. -/
def relativeCell (w : β → ι → ℤ) (v : β → ℝ) : Set (ι → ℝ) :=
  {x | ∃ c : β → ℝ, (∀ i, side (v i) (c i)) ∧ liftMap (embedZ ∘ w) c = (1,x)}

theorem relativeCell_subset (w : β → ι → ℤ) (v : β → ℝ) :
    relativeCell w v ⊆ convexHull ℝ (Set.range (embedZ ∘ w)) := by
  rintro x ⟨c,hc,he⟩
  exact (lift_hull _ _).mp ⟨c,fun i => (hc i).1,he⟩

variable {J : Type} [Fintype J]

omit [Fintype ι] [Fintype J] in
theorem relativeCell_image (F : Frame β J) (w : β → ι → ℤ) (L : (J → ℝ) →ₗ[ℝ] (ι → ℝ))
    (a : ι → ℝ) (hw : ∀ i, L (embedZ (F.vertices i)) + a = embedZ (w i)) (v : β → ℝ) :
    relativeCell w v = (fun x => L x + a) '' F.halfOpen v := by
  have h (c : β → ℝ) (hc : ∑ i, c i = 1) :
      ∑ i, c i • embedZ (w i) = L (∑ i, c i • embedZ (F.vertices i)) + a := by
    simp_rw [← hw,smul_add]
    rw [sum_add_distrib,← sum_smul,hc,one_smul,map_sum]
    simp only [map_smul]
  ext x
  constructor
  · rintro ⟨c,hc,he⟩
    have h₁ : ∑ i, c i = 1 := congrArg Prod.fst he
    have h₂ : ∑ i, c i • embedZ (w i) = x := congrArg Prod.snd he
    refine ⟨(F.coord.symm c).2,?_,?_⟩
    · have e : (F.coord.symm c).1 = 1 := by rw [F.inverse]; exact h₁
      change ∀ i, side (v i) (F.coord (1,(F.coord.symm c).2) i)
      rw [← e,Prod.mk.eta,LinearEquiv.apply_symm_apply]
      exact hc
    rw [F.inverse]
    exact (h c h₁).symm.trans h₂
  rintro ⟨y,hy,rfl⟩
  let c := F.coord (1,y)
  have e := (F.inverse c).symm.trans (F.coord.symm_apply_apply (1,y))
  have h₁ : ∑ i, c i = 1 := congrArg Prod.fst e
  have h₂ : ∑ i, c i • embedZ (F.vertices i) = y := congrArg Prod.snd e
  exact ⟨c,hy,Prod.ext h₁ ((h c h₁).trans (congrArg (fun z => L z + a) h₂))⟩

open Module

theorem relativeCell_by_basis (w : β → ι → ℤ) (hi : AffineIndependent ℝ (embedZ ∘ w))
    (k : β) (v : β → ℝ) (hv : ∀ i, v i ≠ 0)
    [IsZLattice ℝ (induced (affineSpan ℝ (convexHull ℝ (embedZ '' Set.range w))).direction)]
    (b : Basis J ℤ (induced (affineSpan ℝ (convexHull ℝ (embedZ '' Set.range w))).direction)) :
    ∃ p : ℝ[X], p.natDegree ≤ Fintype.card ι ∧ ∀ t : ℕ, 0 < t →
      p.eval (t : ℝ) = count (relativeCell w v) t ∧
      p.eval (-(t : ℝ)) = (-1 : ℝ)^(Fintype.card β - 1) * count (relativeCell w (-v)) t := by
  let _ : Nonempty β := ⟨k⟩
  let S := convexHull ℝ (embedZ '' Set.range w)
  have hs : IntegralHull S := ⟨_,Set.finite_range _,rfl⟩
  have hw (i : β) : embedZ (w i) ∈ S :=
    subset_convexHull ℝ _ (Set.mem_image_of_mem _ (Set.mem_range_self i))
  have h₀ : embedZ (w k) ∈ standardGrid ι := (mem_standardGrid _).mpr ⟨_,rfl⟩
  obtain ⟨P,L,_,_,hinj,hL,he,_⟩ := affine_chart hs ⟨_,hw k⟩ (subset_affineSpan _ _ (hw k))
    h₀ (convex_convexHull _ _) b
  have pull (i : β) : ∃ z : J → ℤ, L (embedZ z) + embedZ (w k) = embedZ (w i) := by
    have hh : embedZ (w i) ∈ (fun x => L x + embedZ (w k)) '' P := by rw [he]; exact hw i
    obtain ⟨x,_,hx⟩ := hh
    have hx' : L x + embedZ (w k) ∈ standardGrid ι := by
      rw [show L x + embedZ (w k) = embedZ (w i) from hx]
      exact (mem_standardGrid _).mpr ⟨_,rfl⟩
    have hg : L x ∈ standardGrid ι := by simpa using (standardGrid ι).sub_mem hx' h₀
    obtain ⟨z,rfl⟩ := (mem_standardGrid _).mp ((hL _).mp hg)
    exact ⟨z,hx⟩
  choose u hu using pull
  have hi' : AffineIndependent ℝ (embedZ ∘ u) := by
    let f := L.toAffineMap + AffineMap.const ℝ _ (embedZ (w k))
    apply AffineIndependent.of_comp f
    rw [show f ∘ (embedZ ∘ u) = embedZ ∘ w from funext hu]
    exact hi
  have hr := finrank_eq_card_basis (b.ofZLatticeBasis ℝ _)
  rw [affineSpan_convexHull,direction_affineSpan,← Set.range_comp] at hr
  have hc : Fintype.card β = Fintype.card J + 1 := by
    rw [← hr,hi.finrank_vectorSpan_add_one]
  have hle : Fintype.card J ≤ Fintype.card ι := by
    rw [← hr,← finrank_pi ℝ]
    exact Submodule.finrank_le _
  let F := ofAffine u hi' hc
  refine ⟨F.poly v,(F.poly_degree v).trans hle,?_⟩
  intro t ht
  rw [relativeCell_image F w L _ hu v,relativeCell_image F w L _ hu (-v),
    embed_count L hinj hL h₀ _ ht,embed_count L hinj hL h₀ _ ht,hc,Nat.add_sub_cancel]
  exact F.halfOpen_eval hv ht

theorem relativeCell_ehrhart [Nonempty β] (w : β → ι → ℤ)
    (hi : AffineIndependent ℝ (embedZ ∘ w)) (v : β → ℝ) (hv : ∀ i, v i ≠ 0) :
    ∃ p : ℝ[X], p.natDegree ≤ Fintype.card ι ∧ ∀ t : ℕ, 0 < t →
      p.eval (t : ℝ) = count (relativeCell w v) t ∧
      p.eval (-(t : ℝ)) = (-1 : ℝ)^(Fintype.card β - 1) * count (relativeCell w (-v)) t := by
  let k := Classical.arbitrary β
  let _ := integral_direction (Set.mem_range_self (f := w) k)
  exact relativeCell_by_basis w hi k v hv (Free.chooseBasis ℤ _)

/-- Each summand has its own set of vertices and its own reciprocity sign.
Reversing facets need not preserve disjointness. -/
theorem mixed_halfOpen_union {B : α → Type} [∀ j, Fintype (B j)] [∀ j, Nonempty (B j)]
    (w : ∀ j, B j → ι → ℤ) (hi : ∀ j, AffineIndependent ℝ (embedZ ∘ w j))
    (v : ∀ j, B j → ℝ) (hv : ∀ j i, v j i ≠ 0)
    (hd : Set.univ.PairwiseDisjoint (fun j => relativeCell (w j) (v j))) :
    ∃ p : ℝ[X], p.natDegree ≤ Fintype.card ι ∧ ∀ t : ℕ, 0 < t →
      p.eval (t : ℝ) = count (⋃ j, relativeCell (w j) (v j)) t ∧
      p.eval (-(t : ℝ)) = ∑ j, (-1 : ℝ)^(Fintype.card (B j) - 1) *
        count (relativeCell (w j) (-(v j))) t := by
  choose p hp he using fun j => relativeCell_ehrhart (w j) (hi j) (v j) (hv j)
  refine ⟨∑ j, p j,natDegree_sum_le_of_forall_le _ _ (fun j _ => hp j),?_⟩
  intro t ht
  rw [count_disjoint hd (fun j => ⟨_,relativeCell_subset _ _,
    (Set.finite_range _).isCompact_convexHull ℝ⟩) ht,Nat.cast_sum,eval_finsetSum,eval_finsetSum]
  exact ⟨sum_congr rfl (fun i _ => (he i t ht).1),sum_congr rfl (fun i _ => (he i t ht).2)⟩

end AlgebraicLifting.Ehrhart

