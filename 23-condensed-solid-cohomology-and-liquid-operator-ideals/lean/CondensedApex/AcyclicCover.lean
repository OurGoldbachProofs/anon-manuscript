import CondensedFrontier.FilteredClean
import CondensedFrontier.Quotient
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier
namespace CondensedApex.Cohomology
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
open CategoryTheory.Abelian CondensedDeepExt.Solid
open CondensedFrontier.Tensor.Resolution
attribute [local instance] HasDerivedCategory.standard
variable {J : Type} [SmallCategory J] {X Y V : A}

def FreeOfHigher (X Y : A) := ∀ n : ℕ, Subsingleton (Ext.{0} X Y (n+1))

theorem on_sum {I : Type} (M : I → A) (h : ∀ i, FreeOfHigher (M i) Y) :
    FreeOfHigher (∐ M) Y := by
  intro n
  have := single_sums I 0
  let t := isColimitOfPreserves (singleFunctor A 0) (colimit.isColimit (Discrete.functor M))
  refine ⟨fun a b => Ext.homEquiv.injective (t.hom_ext ?_)⟩
  rintro ⟨i⟩
  have hz := h i n
  have hs := (Ext.homEquiv (X := M i) (Y := Y) (n := n+1)).symm.injective.subsingleton
  exact hs.elim _ _

lemma summand (i : X ⟶ V) [IsSplitMono i] (h : FreeOfHigher V Y) : FreeOfHigher X Y := by
  intro n
  let f := (Ext.mk₀ (retraction i)).precomp Y (zero_add (n+1))
  have hi : Function.Injective f := by
    apply Function.LeftInverse.injective (g := (Ext.mk₀ i).precomp Y (zero_add (n+1)))
    intro x
    change (Ext.mk₀ i).comp ((Ext.mk₀ _).comp x (zero_add _)) (zero_add _) = x
    rw [← Ext.comp_assoc _ _ _ (add_zero 0) (zero_add (n+1)) (by omega : 0+0+(n+1) = n+1),
      Ext.mk₀_comp_mk₀,IsSplitMono.id,Ext.mk₀_id_comp]
  have := h n
  exact hi.subsingleton

abbrev next (F : J ⥤ A) := (sequence F).X₁

theorem next_clean (F : J ⥤ A) (h : ∀ i, FreeOfHigher (F.obj i) Y) (j : J) :
    FreeOfHigher ((next F).obj j) Y := by
  have := split F j
  exact summand ((sequence F).f.app j) (on_sum (row F j) (fun k => h k.1))

theorem cover_clean (F : J ⥤ A) (h : ∀ i, FreeOfHigher (F.obj i) Y) :
    FreeOfHigher (colimit (cover F)) Y := by
  let e := (colimit.isColimit (cover F)).coconePointUniqueUpToIso (augmentationColimit F)
  intro n
  have := on_sum F.obj h n
  exact (extSourceIso Y e (n+1)).toEquiv.subsingleton

variable [IsFiltered J]

def move (F : J ⥤ A) (h : ∀ i, FreeOfHigher (F.obj i) Y) (n : ℕ) :
    Ext.{0} (colimit (next F)) Y (n+1) ≃+ Ext.{0} (colimit F) Y (n+2) := by
  let s := (exact F).map_of_exact colim
  have e : 1+(n+1) = n+2 := by omega
  refine AddEquiv.ofBijective (s.extClass.precomp Y e) ⟨?_,?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨u,hu⟩ := Ext.contravariant_sequence_exact₁ s Y x e hx
    rw [← hu,(cover_clean F h n).elim u 0,Ext.comp_zero]
  · exact fun x => Ext.contravariant_sequence_exact₃ s Y x
      ((cover_clean F h (n+1)).elim _ _) e

end CondensedApex.Cohomology
