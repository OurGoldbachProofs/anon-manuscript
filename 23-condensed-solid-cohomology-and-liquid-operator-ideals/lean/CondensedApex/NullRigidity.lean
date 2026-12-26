import CondensedApex.Contraction
import CondensedFrontier.Corona
import CondensedFrontier.Detection
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier
namespace CondensedApex.Corona
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)

open CategoryTheory.Abelian CondensedApex.Division
variable {p : ℕ} {X Y : A}

lemma complete_map (h : Complete p Y) : IsIso ((differenceMap p).app Y) := by
  apply (isIso_iff_yoneda_map_bijective _).mpr
  intro V
  let a := projections V Y
  rw [← Function.Bijective.of_comp_iff' a.bijective]
  convert (h V).comp a.bijective using 1 <;> try rfl
  funext g i
  change (_ ≫ _) ≫ coord _ i = g ≫ coord _ i - p • (g ≫ coord _ (i+1))
  rw [Category.assoc,difference_coord,Preadditive.comp_sub,Preadditive.comp_nsmul]

lemma null_complete (h : Complete p Y) : Complete p (cZero Y) := by
  intro V
  let e := (ihom.adjunction (nullSeqQuotientMod ℤ)).homAddEquiv V Y
  let a := AddEquiv.piCongrRight fun _ : ℕ => e
  apply Internal.bij_square _ _ a.toEquiv a.toEquiv _ (h _)
  intro u
  funext i
  exact (e.map_sub _ _).trans (congrArg (e (u i) - ·) (map_nsmul e _ _))

lemma dense (hp : 2 ≤ p) (h : Complete p Y) :
    Function.Bijective (fun f : integral p ⟶ Y => fun i => (basis i ≫ generators p) ≫ f) := by
  have ho : NullExt (cZero (CondensedDeep.Circle (fixedBase p))) Y := by
    obtain ⟨u,hu,hz⟩ := compatible_source (functor_scalar Null p (local_circle_mul_iso p))
    have := copies_limits
    have := copies_colimits
    have := power_add
    exact detection _ _ _ u hu hz (complete_map h)
  let e := restrictExt ((diagonal_sequence (w := fixedBase p) (fun _ => hp)).map_of_exact Null) ho 0
  let a : (integral p ⟶ Y) ≃+ (cZero Z ⟶ Y) :=
    (Ext.addEquiv₀.symm.trans e).trans Ext.addEquiv₀
  let b := (a.trans (transportHom finiteUnit.symm (Iso.refl Y))).trans (observe Y)
  convert b.bijective using 1
  funext f i
  have he : a f = Null.map (diagonal (fixedBase p)) ≫ f := by
    apply (Ext.mk₀_bijective _ _).injective
    change Ext.addEquiv₀.symm (Ext.addEquiv₀
      ((Ext.mk₀ (Null.map (diagonal (fixedBase p)))).comp (Ext.mk₀ f) (zero_add 0))) = _
    rw [AddEquiv.symm_apply_apply,Ext.mk₀_comp_mk₀]
  change _ = observe Y (finiteUnit.symm.homCongr (Iso.refl _) (a f)) i
  rw [observe_apply,Iso.homCongr_apply,Iso.refl_hom,Category.comp_id,Iso.symm_inv,
    he,generators,Category.assoc,Category.assoc]

end CondensedApex.Corona
