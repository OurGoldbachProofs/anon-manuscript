import CondensedAnalytic.LiquidTheory.CoherentColimits
import Mathlib.CategoryTheory.Limits.Types.Equalizers

/-! Descent of sections along a single surjection and a closed binary cover.
All tests are morphisms from free light condensed modules. -/
noncomputable section
open CategoryTheory Limits Opposite LiquidNullSequence
namespace CondensedAnalytic.LiquidTheory

abbrev Fr := LiquidNullSequence.Free
abbrev FrMap {X Y : LightProfinite.{0}} (f : X ⟶ Y) := freeProfinite.map f

variable {X Y : LightProfinite.{0}} {M : LightCondAb}

theorem free_descend (q : X ⟶ Y) (hq : Function.Surjective q) (f : Fr X ⟶ M)
    (h : ∀ {Z : LightProfinite.{0}} (a b : Z ⟶ X), a ≫ q = b ≫ q →
      FrMap a ≫ f = FrMap b ≫ f) :
    ∃! g : Fr Y ⟶ M, FrMap q ≫ g = f := by
  have : EffectiveEpi q := (LightProfinite.effectiveEpi_iff_surjective q).mpr hq
  let N := (LightCondensed.forget ℤ).obj M
  let c := pullback.cone q q
  have lim := ((Presheaf.isSheaf_iff_preservesFiniteProducts_and_equalizerCondition
    N.obj).mp N.property).2 q c (pullback.isLimit q q)
  have he := congrArg (freeSectionEquiv c.pt M) (h c.fst c.snd c.condition)
  unfold FrMap at he
  rw [freeSectionEquiv_natural, freeSectionEquiv_natural] at he
  obtain ⟨y, hy, _⟩ := Types.unique_of_type_equalizer _ _ lim.some
    (freeSectionEquiv X M f) he
  have : Epi (FrMap q) := epi_freeMap _ hq
  have hfac : FrMap q ≫ (freeSectionEquiv Y M).symm y = f := by
    apply (freeSectionEquiv X M).injective
    exact (freeSectionEquiv_natural q _).trans
      ((congrArg (M.obj.map q.op) ((freeSectionEquiv Y M).apply_symm_apply y)).trans hy)
  exact ⟨_, hfac, fun _ hg => (cancel_epi (FrMap q)).mp (hg.trans hfac.symm)⟩

theorem free_closed_cover (A B : Set X) (hA : IsClosed A) (hB : IsClosed B)
    (hu : ∀ x : X, x ∈ A ∨ x ∈ B) {u v : Fr X ⟶ M}
    (ha : ∀ {Z : LightProfinite.{0}} (i : Z ⟶ X), (∀ z : Z, i z ∈ A) →
      FrMap i ≫ u = FrMap i ≫ v)
    (hb : ∀ {Z : LightProfinite.{0}} (i : Z ⟶ X), (∀ z : Z, i z ∈ B) →
      FrMap i ≫ u = FrMap i ≫ v) : u = v := by
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA.isCompact
  let : CompactSpace B := isCompact_iff_compactSpace.mp hB.isCompact
  let S := LightProfinite.of A
  let T := LightProfinite.of B
  let i : S ⟶ X := CompHausLike.ofHom _ ⟨Subtype.val, continuous_subtype_val⟩
  let j : T ⟶ X := CompHausLike.ofHom _ ⟨Subtype.val, continuous_subtype_val⟩
  let c := CompHausLike.coproductCocone S T
  let hc := CompHausLike.coproductIsColimit S T
  let p : c.pt ⟶ X := hc.desc (BinaryCofan.mk i j)
  have hp : c.inl ≫ p = i := hc.fac _ ⟨WalkingPair.left⟩
  have hq : c.inr ≫ p = j := hc.fac _ ⟨WalkingPair.right⟩
  have ep : Epi (freeProfinite.map p) := by
    apply epi_freeMap
    intro x
    rcases hu x with hx|hx
    · exact ⟨c.inl ⟨x,hx⟩, congrArg (fun a : S ⟶ X => a ⟨x,hx⟩) hp⟩
    · exact ⟨c.inr ⟨x,hx⟩, congrArg (fun a : T ⟶ X => a ⟨x,hx⟩) hq⟩
  apply (cancel_epi (freeProfinite.map p)).mp
  have := (LightCondensed.freeForgetAdjunction ℤ).isLeftAdjoint
  have hm := BinaryCofan.isColimitMapCoconeEquiv (F := freeProfinite)
    (isColimitOfPreserves freeProfinite hc)
  apply BinaryCofan.IsColimit.hom_ext hm
  · change freeProfinite.map c.inl ≫ freeProfinite.map p ≫ u =
      freeProfinite.map c.inl ≫ freeProfinite.map p ≫ v
    rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, hp]
    exact ha i fun z => z.property
  · change freeProfinite.map c.inr ≫ freeProfinite.map p ≫ u =
      freeProfinite.map c.inr ≫ freeProfinite.map p ≫ v
    rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, hq]
    exact hb j fun z => z.property

end CondensedAnalytic.LiquidTheory
