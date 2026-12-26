import CondensedFrontier.FilteredCover

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory DerivedCategory
open DerivedCondensed.Light SolidDerivedAPI NullSequenceAPI
open LiquidNullSequence CondensedDeep CondensedDeepExt CondensedDeepExt.Solid
namespace CondensedFrontier.Tensor
local notation "A" => LightCondAb
variable [HasDerivedCategory LightCondAb]
variable {J : Type} [SmallCategory J]

abbrev Clean (W : DSolid) (X : A) :=
  ∀ j : ℤ, j ≠ 0 → IsZero ((Solid.coeff W j).obj X)

namespace Resolution

omit [HasDerivedCategory LightCondAb] in
lemma split_mono (F : J ⥤ A) (T : A ⥤ A) (j : J) :
    Mono (T.map ((sequence F).f.app j)) := by
  have := split F j
  infer_instance

omit [HasDerivedCategory LightCondAb] in
lemma first_mono [IsFiltered J] (F : J ⥤ A) (T : A ⥤ A)
    [PreservesColimitsOfShape J T] : Mono (T.map (colim.map (sequence F).f)) := by
  let e := preservesColimitNatIso (J := J) T
  let i := Functor.whiskerRight (sequence F).f T
  have : ∀ j, Mono (i.app j) := split_mono F T
  have := NatTrans.mono_of_mono_app i
  have : Mono (colim.map i) := colim.map_mono _
  have h : Mono (e.hom.app (sequence F).X₁ ≫ colim.map i) := by infer_instance
  have h' := e.hom.naturality (sequence F).f
  change (colim ⋙ T).map (sequence F).f ≫ e.hom.app _ =
    e.hom.app (sequence F).X₁ ≫ colim.map i at h'
  rw [← h'] at h
  exact @mono_of_mono A _ _ _ _ _ _ h

lemma sums (W : DSolid) {I : Type} (X : I → A)
    (hX : ∀ i, Clean W (X i))
    (hs : ∀ n : ℤ, PreservesColimitsOfShape (Discrete I) (Solid.coeff W n)) :
    Clean W (∐ X) := by
  intro n hn
  have := hs n
  apply IsZero.of_iso _ (PreservesCoproduct.iso (Solid.coeff W n) X)
  rw [IsZero.iff_id_eq_zero]
  apply Sigma.hom_ext
  exact fun i => (hX i n hn).eq_of_src _ _

lemma shift (W : DSolid) {S : ShortComplex A} (he : S.ShortExact)
    (n : ℤ) (hz : IsZero ((Solid.coeff W n).obj S.X₂))
    (hm : Mono ((Solid.coeff W (n + 1)).map S.f)) :
    IsZero ((Solid.coeff W n).obj S.X₃) := by
  let := (solidLeft W).shift
  have := (solidLeft W).triangulated
  have ht := (Solid.action W).map_distinguished _ he.singleTriangle_distinguished
  have hd := (HomologySequence.exact₁ _ ht n (n+1) rfl).mono_g_iff.mp hm
  exact (HomologySequence.exact₃ _ ht n (n+1) rfl).isZero_X₂ (hz.eq_of_src _ _) hd

variable [IsFiltered J]

lemma dimension (W : DSolid) (F : J ⥤ A) (hF : ∀ j, Clean W (F.obj j))
    [PreservesColimitsOfShape J (Solid.coeff W 0)]
    (hs : ∀ (I : Type) (n : ℤ), PreservesColimitsOfShape (Discrete I) (Solid.coeff W n))
    (k : ℕ) : IsZero ((Solid.coeff W (-1-(k : ℤ))).obj (colimit F)) := by
  induction k generalizing F with
  | zero =>
    have hz := sums W F.obj hF (hs J)
    have e := (colimit.isColimit (cover F)).coconePointUniqueUpToIso (augmentationColimit F)
    apply shift W ((exact F).map_of_exact colim)
    · exact (hz _ (by omega)).of_iso ((Solid.coeff W _).mapIso e)
    · rw [show (-1-(0 : ℕ) : ℤ)+1 = 0 by omega]
      exact first_mono F (Solid.coeff W 0)
  | succ k ih =>
    have hz := sums W F.obj hF (hs J)
    have e := (colimit.isColimit (cover F)).coconePointUniqueUpToIso (augmentationColimit F)
    apply shift W ((exact F).map_of_exact colim)
    · exact (hz _ (by omega)).of_iso ((Solid.coeff W _).mapIso e)
    · rw [show (-1-((k+1 : ℕ) : ℤ))+1 = -1-(k : ℤ) by omega]
      refine (ih (sequence F).X₁ ?_).mono _
      intro j n hn
      have := split_mono F (Solid.coeff W n) j
      exact IsZero.of_mono ((Solid.coeff W n).map ((sequence F).f.app j))
        (sums W (row F j) (fun z => hF z.1) (hs _) n hn)

end Resolution

/-- Vanishing away from degree zero passes through a filtered colimit. -/
theorem clean_colimit [IsFiltered J] (W : DSolid) (F : J ⥤ A) (c : Cocone F)
    (hc : IsColimit c) (hF : ∀ j, Clean W (F.obj j))
    [PreservesColimitsOfShape J (Solid.coeff W 0)]
    (hs : ∀ (I : Type) (n : ℤ), PreservesColimitsOfShape (Discrete I) (Solid.coeff W n))
    (hpos : ∀ (X : A) (j : ℤ), 0 < j → IsZero ((Solid.coeff W j).obj X)) :
    Clean W c.pt := by
  intro j hj
  rcases lt_or_gt_of_ne hj with h|h
  · apply IsZero.of_iso _ ((Solid.coeff W j).mapIso
      (hc.coconePointUniqueUpToIso (colimit.isColimit F)))
    exact (show -1-((-1-j).toNat : ℤ) = j by omega) ▸
      Resolution.dimension W F hF hs (-1-j).toNat
  · exact hpos _ _ h

end CondensedFrontier.Tensor
