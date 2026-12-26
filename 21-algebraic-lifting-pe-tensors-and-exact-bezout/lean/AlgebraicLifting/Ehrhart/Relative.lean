import AlgebraicLifting.Ehrhart.Families
import AlgebraicLifting.Ehrhart.Rational

/-! Lower-dimensional integral convex hulls.  A basis of the saturated
lattice in the affine span transports every dilation and the intrinsic interior. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Ehrhart
open Finset Filter Topology
open scoped Pointwise

open MixedVolume Polynomial Module
variable {ι J : Type} [Fintype ι] [Fintype J]

def induced (D : Submodule ℝ (ι → ℝ)) := ZLattice.comap ℝ (standardGrid ι) D.subtype

instance (D : Submodule ℝ (ι → ℝ)) : DiscreteTopology (induced D) := by
  let _ : DiscreteTopology (standardGrid ι) := by unfold standardGrid; infer_instance
  exact ZLattice.comap_discreteTopology _ _ D.subtype.continuous_of_finiteDimensional
    Subtype.val_injective

theorem integral_direction {V : Set (ι → ℤ)} {a : ι → ℤ} (ha : a ∈ V) :
    IsZLattice ℝ (induced (affineSpan ℝ (convexHull ℝ (embedZ '' V))).direction) := by
  rw [affineSpan_convexHull,direction_affineSpan]
  let D := vectorSpan ℝ (embedZ '' V)
  refine ⟨?_⟩
  apply Submodule.map_injective_of_injective (f := D.subtype) Subtype.val_injective
  rw [Submodule.map_span,Submodule.map_top,Submodule.range_subtype]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have hD : D = Submodule.span ℝ ((fun y => y -ᵥ embedZ a) '' (embedZ '' V)) :=
    vectorSpan_eq_span_vsub_set_right _ (Set.mem_image_of_mem _ ha)
  refine hD.le.trans (Submodule.span_mono ?_)
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  refine ⟨⟨_,vsub_mem_vectorSpan _ (Set.mem_image_of_mem _ hz)
    (Set.mem_image_of_mem _ ha)⟩,?_,rfl⟩
  change embedZ z - embedZ a ∈ standardGrid ι
  exact (standardGrid ι).sub_mem ((mem_standardGrid _).mpr ⟨_,rfl⟩)
    ((mem_standardGrid _).mpr ⟨_,rfl⟩)

theorem basis_grid (D : Submodule ℝ (ι → ℝ)) [IsZLattice ℝ (induced D)]
    (b : Basis J ℤ (induced D)) (x : J → ℝ) :
    ((b.ofZLatticeBasis ℝ (induced D)).equivFunL.symm x).val ∈ standardGrid ι ↔
      x ∈ standardGrid J := by
  let B := b.ofZLatticeBasis ℝ (induced D)
  have he : ∀ y : D, y.val ∈ standardGrid ι ↔ ∀ j, B.equivFunL y j ∈
      Set.range (algebraMap ℤ ℝ) := by
    intro y
    change y ∈ induced D ↔ _
    have hsp : Submodule.span ℤ (Set.range B) = induced D := b.ofZLatticeBasis_span ℝ
    exact (show y ∈ induced D ↔ y ∈ Submodule.span ℤ (Set.range B) by rw [hsp]).trans
      (Basis.mem_span_iff_repr_mem ℤ B y)
  change (B.equivFunL.symm x).val ∈ standardGrid ι ↔ _
  rw [he,ContinuousLinearEquiv.apply_symm_apply,standardGrid,Basis.mem_span_iff_repr_mem]
  simp only [Pi.basisFun_repr]

theorem grid_count_affine (f : (J → ℝ) →ᵃ[ℝ] (ι → ℝ)) (hf : Function.Injective f)
    (h : ∀ x, f.linear x ∈ standardGrid ι ↔ x ∈ standardGrid J)
    (h₀ : f 0 ∈ standardGrid ι) (S : Set (J → ℝ)) {t : ℕ} (ht : 0 < t) :
    count (f '' S) t = count S t := by
  have ht' : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  have hm (x : J → ℝ) : f x ∈ mesh ι t ↔ x ∈ mesh J t := by
    rw [mesh,mesh,Set.mem_inv_smul_set_iff₀ ht',Set.mem_inv_smul_set_iff₀ ht']
    have h₀' : (t : ℝ) • f 0 ∈ standardGrid ι := by
      rw [Nat.cast_smul_eq_nsmul,← natCast_zsmul]
      exact Submodule.smul_mem _ _ h₀
    rw [show f x = f.linear x + f 0 by simpa only [vadd_eq_add,add_zero] using (f.map_vadd 0 x),smul_add,
      ← map_smul,SetLike.mem_coe,SetLike.mem_coe,← h]
    exact ⟨fun hy => (by simpa using (standardGrid ι).sub_mem hy h₀'),
      fun hy => (standardGrid ι).add_mem hy h₀'⟩
  rw [signed_grid _ ht,signed_grid _ ht]
  symm
  let g : ↥(S ∩ mesh J t) → ↥((f '' S) ∩ mesh ι t) := fun x =>
    ⟨f x.val,Set.mem_image_of_mem _ x.property.1,(hm _).mpr x.property.2⟩
  refine Nat.card_eq_of_bijective g ⟨fun _ _ he => Subtype.ext (hf (congrArg Subtype.val he)),?_⟩
  rintro ⟨_,⟨x,hx,rfl⟩,hx'⟩
  exact ⟨⟨x,hx,(hm _).mp hx'⟩,rfl⟩

theorem affine_pullback {S : Set (ι → ℝ)} (f : (J → ℝ) →ᵃ[ℝ] (ι → ℝ))
    (hf : Function.Injective f) (hg : ∀ x, f x ∈ standardGrid ι → x ∈ standardGrid J)
    (hr : S ⊆ Set.range f) (hs : IntegralHull S) : IntegralHull (f ⁻¹' S) := by
  obtain ⟨V,hv,rfl⟩ := hs
  let W := f ⁻¹' (embedZ '' V)
  have hw : W ⊆ Set.range embedZ := by
    rintro x ⟨z,_,hz⟩
    exact (mem_standardGrid _).mp (hg x ((mem_standardGrid _).mpr ⟨_,hz⟩))
  have he : Function.Injective (embedZ (ι := J)) :=
    fun _ _ h => funext fun j => Int.cast_injective (α := ℝ) (congrFun h j)
  have hf' : W.Finite := (hv.image embedZ).preimage hf.injOn
  refine ⟨embedZ ⁻¹' W,hf'.preimage he.injOn,?_⟩
  rw [Set.image_preimage_eq_of_subset hw]
  apply (Set.image_injective.mpr hf)
  rw [Set.image_preimage_eq_of_subset hr,f.image_convexHull,
    show f '' W = embedZ '' V from Set.image_preimage_eq_of_subset
      ((subset_convexHull ℝ _).trans hr)]

/-- Relative Ehrhart theory, also for points and non-spanning zonotopes. -/
def IsRelativeEhrhart (S : Set (ι → ℝ)) (p : ℝ[X]) : Prop :=
  p.natDegree = finrank ℝ (vectorSpan ℝ S) ∧ p.coeff 0 = 1 ∧
  (∀ t : ℕ, p.eval (t : ℝ) = count S t) ∧
  ∀ t : ℕ, 0 < t → p.eval (-(t : ℝ)) =
    (-1 : ℝ)^p.natDegree * count (intrinsicInterior ℝ S) t

theorem affine_chart {S : Set (ι → ℝ)} (hs : IntegralHull S) (hne : S.Nonempty)
    {a : ι → ℝ} (ha : a ∈ affineSpan ℝ S) (h₀ : a ∈ standardGrid ι) (hc : Convex ℝ S)
    [IsZLattice ℝ (induced (affineSpan ℝ S).direction)]
    (b : Basis J ℤ (induced (affineSpan ℝ S).direction)) :
    ∃ (P : Set (J → ℝ)) (L : (J → ℝ) →ₗ[ℝ] (ι → ℝ)), IntegralHull P ∧
      (interior P).Nonempty ∧ Function.Injective L ∧
      (∀ x, L x ∈ standardGrid ι ↔ x ∈ standardGrid J) ∧
      (fun x => L x + a) '' P = S ∧
      (fun x => L x + a) '' interior P = intrinsicInterior ℝ S := by
  let A := affineSpan ℝ S
  let D := A.direction
  let B : Basis J ℝ D := b.ofZLatticeBasis ℝ (induced D)
  let x₀ : A := ⟨a,ha⟩
  let _ : Nonempty A := ⟨x₀⟩
  let H : (J → ℝ) ≃ₜ A :=
    B.equivFunL.symm.toHomeomorph.trans (Homeomorph.vaddConst x₀)
  let L : (J → ℝ) →ₗ[ℝ] (ι → ℝ) := D.subtype.comp B.equivFunL.symm.toLinearMap
  let f : (J → ℝ) →ᵃ[ℝ] (ι → ℝ) := L.toAffineMap + AffineMap.const ℝ _ (a)
  have hf : (f : (J → ℝ) → ι → ℝ) = Subtype.val ∘ H := rfl
  have hi : Function.Injective f := Subtype.val_injective.comp H.injective
  have hr : S ⊆ Set.range f := by
    intro y hy
    let y' : A := ⟨y,subset_affineSpan _ _ hy⟩
    exact ⟨H.symm y',congrArg Subtype.val (H.apply_symm_apply y')⟩
  have hL (x : J → ℝ) : L x ∈ standardGrid ι ↔ x ∈ standardGrid J := basis_grid _ b x
  have hg : ∀ x, f x ∈ standardGrid ι → x ∈ standardGrid J := by
    intro x hx
    apply (hL x).mp
    change L x + a ∈ _ at hx
    simpa using (standardGrid ι).sub_mem hx h₀
  have hp := affine_pullback f hi hg hr hs
  have he : f '' interior (f ⁻¹' S) = intrinsicInterior ℝ S := by
    rw [hf,Set.preimage_comp,Set.image_comp,H.image_interior,H.image_preimage]
    rfl
  have hn : (interior (f ⁻¹' S)).Nonempty :=
    Set.image_nonempty.mp (he.symm ▸ Set.Nonempty.intrinsicInterior hc hne)
  refine ⟨_,L,hp,hn,?_,hL,Set.image_preimage_eq_of_subset hr,he⟩
  intro x y h
  apply hi
  exact congrArg (· + a) h

theorem embed_count (L : (J → ℝ) →ₗ[ℝ] (ι → ℝ)) (hi : Function.Injective L)
    (hL : ∀ x, L x ∈ standardGrid ι ↔ x ∈ standardGrid J)
    {a : ι → ℝ} (h₀ : a ∈ standardGrid ι)
    (P : Set (J → ℝ)) {t : ℕ} (ht : 0 < t) : count ((fun x => L x + a) '' P) t = count P t := by
  let f := L.toAffineMap + AffineMap.const ℝ _ a
  apply grid_count_affine f (fun _ _ h => hi (add_right_cancel h)) _ _ P ht
  · intro x
    change L x + (0 : ι → ℝ) ∈ standardGrid ι ↔ _
    rw [add_zero]
    exact hL x
  change L 0 + a ∈ _
  rw [map_zero,zero_add]
  exact h₀

theorem relative_by_basis {S : Set (ι → ℝ)} (hs : IntegralHull S)
    {a : ι → ℤ} (ha : embedZ a ∈ S) (hc : Convex ℝ S)
    [IsZLattice ℝ (induced (affineSpan ℝ S).direction)]
    (b : Basis J ℤ (induced (affineSpan ℝ S).direction)) :
    ∃ p : ℝ[X], IsRelativeEhrhart S p := by
  have h₀ : embedZ a ∈ standardGrid ι := (mem_standardGrid _).mpr ⟨_,rfl⟩
  obtain ⟨P,L,hp,hn,hi,hL,hr,he⟩ := affine_chart hs ⟨_,ha⟩
    (subset_affineSpan _ _ ha) h₀ hc b
  obtain ⟨p,hd,_,hz,hc',hi'⟩ := hp.ehrhart hn
  refine ⟨p,?_,hz,?_,?_⟩
  · rw [hd,← direction_affineSpan]
    exact (finrank_eq_card_basis (b.ofZLatticeBasis ℝ _)).symm
  · intro t
    rcases Nat.eq_zero_or_pos t with rfl|ht
    · rw [count_zero ⟨_,ha⟩,Nat.cast_zero,Nat.cast_one,← coeff_zero_eq_eval_zero,hz]
    rw [hc',← embed_count L hi hL h₀ _ ht,hr]
  intro t ht
  rw [hi' _ ht,← embed_count L hi hL h₀ _ ht,he,hd]

theorem IntegralHull.relative {S : Set (ι → ℝ)} (hs : IntegralHull S) (hn : S.Nonempty) :
    ∃ p : ℝ[X], IsRelativeEhrhart S p := by
  obtain ⟨V,hV,rfl⟩ := hs
  obtain ⟨a,ha⟩ := Set.image_nonempty.mp (convexHull_nonempty_iff.mp hn)
  let _ := integral_direction ha
  exact relative_by_basis ⟨V,hV,rfl⟩ (subset_convexHull ℝ _ (Set.mem_image_of_mem _ ha))
    (convex_convexHull _ _) (Free.chooseBasis ℤ _)

theorem zonotope_relative {β : Type} [Fintype β] (v : β → ι → ℤ) :
    ∃ p : ℝ[X], IsRelativeEhrhart (Convex.zonotope (embedZ ∘ v)) p :=
  (integralZonotope v).relative (Convex.zonotope_body _).ne

variable {D a b : ℕ}

omit [Fintype ι] [Fintype J] in
theorem scale_image (ha : 0 < a) (hb : 0 < b)
    (L : (J → ℝ) →ₗ[ℝ] (ι → ℝ)) {z : ι → ℝ}
    (P : Set (J → ℝ)) :
    (a : ℝ) • ((↑(a*b : ℕ) : ℝ)⁻¹ • ((fun x => L x + (b : ℝ) • z) '' P)) =
    (fun x => L x + z) '' ((b : ℝ)⁻¹ • P) := by
  have ha' : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  rw [smul_smul,Nat.cast_mul,mul_inv,mul_inv_cancel_left₀ ha',← Set.image_smul,← Set.image_smul,
    Set.image_image,Set.image_image]
  simp only [smul_add,inv_smul_smul₀ hb',map_smul]

theorem unfold_count (ha : 0 < a) (hb : 0 < b) {S : Set (ι → ℝ)} {P : Set (J → ℝ)}
    (L : (J → ℝ) →ₗ[ℝ] (ι → ℝ)) (hi : Function.Injective L)
    (hL : ∀ x, L x ∈ standardGrid ι ↔ x ∈ standardGrid J)
    {z : ι → ℝ} (hz : z ∈ standardGrid ι)
    (he : (fun x => L x + (b : ℝ) • z) '' P = S) {k : ℕ} (hk : 0 < k) :
    count ((↑(a*b : ℕ) : ℝ)⁻¹ • S) (a*k) = count ((b : ℝ)⁻¹ • P) k := by
  rw [← he,← embed_count L hi hL hz _ hk,← scale_image ha hb L]
  simp only [count,Nat.cast_mul,smul_smul,mul_assoc,mul_left_comm (a : ℝ) (k : ℝ)]

omit [Fintype ι] in
theorem off_stride {S : Set (ι → ℝ)} {x : ι → ℤ} (hx : embedZ x ∈ S)
    (hd : ∀ n : ℕ, (n : ℤ) ∈ heights D (affineSpan ℝ S) (embedZ x) → a ∣ n)
    {n : ℕ} (hn : ¬ a ∣ n) {T : Set (ι → ℝ)} (ht : T ⊆ S) :
    count ((D : ℝ)⁻¹ • T) n = 0 := by
  apply Nat.card_eq_zero.mpr
  left
  constructor
  rintro ⟨z,hz⟩
  apply hn
  apply hd
  rw [smul_smul,← div_eq_mul_inv] at hz
  obtain ⟨y,hy,he⟩ := Set.mem_smul_set.mp hz
  refine ⟨z,?_⟩
  rw [Int.cast_natCast,← he,← smul_sub]
  exact (affineSpan ℝ S).direction.smul_mem _
    (AffineSubspace.vsub_mem_direction (subset_affineSpan _ _ (ht hy))
      (subset_affineSpan _ _ hx))

theorem rational_by_basis {S : Set (ι → ℝ)} (hs : IntegralHull S)
    {x : ι → ℤ} (hx : embedZ x ∈ S) (hc : Convex ℝ S)
    [IsZLattice ℝ (induced (affineSpan ℝ S).direction)]
    (B : Basis J ℤ (induced (affineSpan ℝ S).direction)) (hD : 0 < D) :
    ∃ p : Fin D → ℝ[X], IsRelativeQuasi hD ((D : ℝ)⁻¹ • S) (finrank ℝ (vectorSpan ℝ S)) p := by
  obtain ⟨a,b,ha,hb,rfl,⟨z,hz⟩,hd⟩ := stride hD (subset_affineSpan ℝ S hx)
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hd' : ((↑(a*b : ℕ) : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hD.ne')
  have hg : embedZ z ∈ standardGrid ι := (mem_standardGrid _).mpr ⟨_,rfl⟩
  have hg' : (b : ℝ) • embedZ z ∈ standardGrid ι := by
    rw [Nat.cast_smul_eq_nsmul,← natCast_zsmul]
    exact Submodule.smul_mem _ _ hg
  obtain ⟨P,L,hp,hn,hi,hL,hr,he⟩ := affine_chart hs ⟨_,hx⟩ hz hg' hc B
  have hQ : ∃ p : Fin b → ℝ[X], IsQuasiEhrhart hb ((b : ℝ)⁻¹ • P) p := by
    obtain ⟨V,hV,rfl⟩ := hp
    rw [← hV.coe_toFinset] at hn ⊢
    exact rational_ehrhart hb _ hn
  obtain ⟨p,hp'⟩ := hQ
  refine ⟨stretch hb p,?_⟩
  rw [← direction_affineSpan,finrank_eq_card_basis (B.ofZLatticeBasis ℝ _)]
  apply stretch_reciprocity ha hb hp'
  · intro k
    constructor
    · rcases Nat.eq_zero_or_pos k with rfl|hk
      · rw [mul_zero,count_zero (Set.Nonempty.smul_set ⟨_,hx⟩),
          count_zero (hn.mono interior_subset).smul_set]
      exact unfold_count ha hb L hi hL hg hr hk
    intro hk
    rw [scaled_intrinsic hd',interior_smul₀ (inv_ne_zero hb')]
    exact unfold_count ha hb L hi hL hg he hk
  intro n hn'
  rw [scaled_intrinsic hd']
  exact ⟨off_stride hx hd hn' Set.Subset.rfl, off_stride hx hd hn' intrinsicInterior_subset⟩

/-- Every nonempty rational polytope presented with a common positive
denominator has period dividing that denominator.  Residue classes missing
the affine span contribute the zero polynomial. -/
theorem IntegralHull.rational {S : Set (ι → ℝ)} (hs : IntegralHull S)
    (hn : S.Nonempty) (hD : 0 < D) :
    ∃ p : Fin D → ℝ[X], IsRelativeQuasi hD ((D : ℝ)⁻¹ • S)
      (finrank ℝ (vectorSpan ℝ S)) p := by
  obtain ⟨V,hV,rfl⟩ := hs
  obtain ⟨x,hx⟩ := Set.image_nonempty.mp (convexHull_nonempty_iff.mp hn)
  let _ := integral_direction hx
  exact rational_by_basis ⟨V,hV,rfl⟩ (subset_convexHull ℝ _ (Set.mem_image_of_mem _ hx))
    (convex_convexHull _ _) (Free.chooseBasis ℤ _) hD

end AlgebraicLifting.Ehrhart
