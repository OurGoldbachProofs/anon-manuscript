import CondensedFrontier.Silence

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory DerivedCategory
open DerivedCondensed.Light SolidDerivedAPI NullSequenceAPI DetectionAPI
open LiquidNullSequence CondensedDeep CondensedDeepExt CondensedDeepExt.Solid
namespace CondensedFrontier.Internal
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
attribute [local instance] HasDerivedCategory.standard

open CategoryTheory.Pretriangulated
local notation "U" => D₀ ProdZ
variable {p : ℕ}
open CategoryTheory.Abelian

abbrev AtSeries (hp : 2 ≤ p) := C (series p) (series_solid hp)
abbrev Pwr := C ProdZ (CondensedAnalytic.LiquidTheory.power_solid ℕ)

def read (hp : 2 ≤ p) (i : ℕ) : AtSeries hp ⟶ target hp :=
  ObjectProperty.homMk ((singleFunctor A 0).map (coord (Adic p) i))

def singleton (X : A) (hx : IsLightSolid X) :
    (ProdZ ⟶ X) ≃ (Pwr ⟶ C X hx) :=
  (Functor.FullyFaithful.ofFullyFaithful (singleFunctor A 0)).homEquiv.trans
    ((derivedLightSolidProperty ℤ).fullyFaithfulι.homEquiv (X := Pwr) (Y := C X hx)).symm

lemma singleton_read (hp : 2 ≤ p) (f : ProdZ ⟶ series p) (i : ℕ) :
    singleton _ (series_solid hp) f ≫ read hp i =
    singleton _ (completion_solid (w := fixedBase p) (fun _ => hp)) (f ≫ coord (Adic p) i) := by
  apply embedSolid.map_injective
  rw [embedSolid.map_comp]
  exact ((singleFunctor A 0).map_comp f (coord (Adic p) i)).symm

lemma read_zero (hp : 2 ≤ p) :
    Function.Bijective (fun f : Pwr ⟶ AtSeries hp => fun i => f ≫ read hp i) := by
  let ht := completion_solid (w := fixedBase p) (fun _ => hp)
  exact bij_square _ _ (singleton _ (series_solid hp)) (Equiv.piCongrRight fun _ => singleton _ ht)
    (fun f => funext fun i => (singleton_read hp f i).symm)
      (projections ProdZ (Adic p)).bijective

lemma read_shift (hp : 2 ≤ p) (n : ℤ) :
    Function.Bijective (fun f : U⟦-n⟧ ⟶ AtSeries hp => fun i => f ≫ read hp i) := by
  let u : U ≅ Pwr := powerIso
  by_cases h : n = 0
  · subst n
    let e : Pwr ≅ U⟦-(0:ℤ)⟧ := u.symm ≪≫ ((shiftFunctorZero DSolid ℤ).app U).symm
    apply bij_square _ _ (e.homCongr (Iso.refl _))
      (Equiv.piCongrRight fun _ => e.homCongr (Iso.refl _)) _ (read_zero hp)
    intro f
    funext i
    change (e.homCongr (Iso.refl _) (f ≫ _)) = _ ≫ _
    rw [Iso.homCongr_apply,Iso.homCongr_apply,Iso.refl_hom,Iso.refl_hom,
      Category.comp_id,Category.comp_id,Category.assoc]
  have hz (X : A) (hx : IsLightSolid X) : Subsingleton (U⟦-n⟧ ⟶ C X hx) := by
    let hU := CondensedAnalytic.LiquidTheory.power_solid ℕ
    have hv := no_maps hU hx n (by
      intro m hm
      cases m with
      | zero => exact False.elim (h hm.symm)
      | succ m => exact CondensedAnalytic.LiquidTheory.prod_ext hx m)
    let t := (shiftFunctor DSolid (-n)).mapIso u
    exact ⟨fun _ _ => (t.homCongr (Iso.refl (C X hx))).injective (hv.elim _ _)⟩
  have := hz _ (series_solid hp)
  have : Subsingleton (U⟦-n⟧ ⟶ target hp) :=
    hz _ (completion_solid (w := fixedBase p) (fun _ => hp))
  exact ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨0,funext fun _ => this.elim _ _⟩⟩

end CondensedFrontier.Internal
