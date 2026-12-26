import CondensedApex.CoronaDual
import CondensedApex.DualExt
import CondensedFrontier.Grid
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier
open CondensedApex.Corona CondensedApex.Division CategoryTheory.Abelian
open CondensedDeepExt.Solid hiding coord assemble assemble_coord
open CondensedFrontier.Internal DetectionAPI
namespace CondensedZenith.Endomorphism
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
attribute [local instance] HasDerivedCategory.standard copies_limits copies_colimits power_add
variable {p : ℕ} {X Y : A}

abbrev ontoQ (p : ℕ) : series p ⟶ corona p := cokernel.π (embedding p)

lemma quotient_complete (hp : 2 ≤ p) : Complete p (corona p) := by
  have h := (short_quotient (integral_mono hp)).map_of_exact powerFunctor
  have a := complete_map (null_complete (adic_complete hp))
  have b := complete_map (product_complete (adic_complete hp))
  have c : IsIso ((differenceMap p).app (corona p)) :=
    @transfer powerFunctor powerFunctor _ _ (differenceMap p) _ ⟨h.exact,h.epi_g⟩
      ⟨h.exact,h.epi_g⟩ a b
  intro V
  let e := projections V (corona p)
  rw [← Function.Bijective.of_comp_iff _ e.bijective]
  convert e.bijective.comp ((isIso_iff_yoneda_map_bijective _).mp c V) using 1 <;> try rfl
  funext g i
  change g ≫ coord _ i - p • (g ≫ coord _ (i+1)) = (_ ≫ _) ≫ coord _ i
  rw [Category.assoc,difference_coord,Preadditive.comp_sub,Preadditive.comp_nsmul]

lemma orthogonal (h : Complete p Y) (hx : IsIso (p • 𝟙 X)) : NullExt X Y := by
  obtain ⟨u,hu,hz⟩ := compatible_source hx
  exact detection _ _ _ u hu hz (complete_map h)

lemma complete_restrict {S : ShortComplex A} (hs : S.ShortExact)
    (h : Complete p Y) (hi : IsIso (p • 𝟙 S.X₃)) :
    Function.Bijective (fun f : S.X₂ ⟶ Y => S.f ≫ f) := by
  let e := restrictExt hs (orthogonal h hi) 0
  let a := (Ext.addEquiv₀.symm.trans e).trans Ext.addEquiv₀
  convert a.bijective using 1
  funext f
  apply (Ext.mk₀_bijective _ _).injective
  change _ = Ext.addEquiv₀.symm (Ext.addEquiv₀
    ((Ext.mk₀ S.f).comp (Ext.mk₀ f) (zero_add 0)))
  rw [AddEquiv.symm_apply_apply,Ext.mk₀_comp_mk₀]

theorem on_series (hp : 2 ≤ p) (h : Complete p Y) :
    Function.Bijective (fun f : series p ⟶ Y =>
      powerFunctor.map (diagonal (fixedBase p)) ≫ f) :=
  complete_restrict ((diagonal_sequence (w := fixedBase p) (fun _ => hp)).map_of_exact powerFunctor)
    h (functor_scalar powerFunctor p (local_circle_mul_iso p))

lemma single_killed (hp : 2 ≤ p) (j : ℕ) : single (Adic p) j ≫ ontoQ p = 0 := by
  apply (complete_restrict (diagonal_sequence (w := fixedBase p) (fun _ => hp))
    (quotient_complete hp) (local_circle_mul_iso p)).1
  apply (cancel_epi atUnit.hom).mp
  change atUnit.hom ≫ diagonal (fixedBase p) ≫ _ = atUnit.hom ≫ diagonal _ ≫ 0
  rw [← Category.assoc (diagonal _),← single_power,Category.assoc (single _ _),← Category.assoc,dirac_single,← Category.assoc,← include_basis_eq]
  unfold ontoQ embedding
  erw [Category.assoc,cokernel.condition (includeSeq (Adic p)),comp_zero]

end CondensedZenith.Endomorphism
