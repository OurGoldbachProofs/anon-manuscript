import CondensedDeepExt.HomConcentration
import CondensedDeepExt.HomLocal
import CondensedDeepExt.TensorTable

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.MonoidalCategory
open LiquidNullSequence DerivedCondensed.Light CondensedAnalytic.LiquidTheory
open CondensedDeep CondensedDeepExt
namespace CondensedFrontier
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
local notation "Fr" => LiquidNullSequence.Free

abbrev Null := ihom (nullSeqQuotientMod ℤ)
abbrev cZero (X : A) := Null.obj X
abbrev integral (p : ℕ) := cZero (Adic p)
abbrev rational (p : ℕ) := cZero (LocalField p)
abbrev productSpace (X : A) := ∏ᶜ fun _ : ℕ => X
abbrev series (p : ℕ) := productSpace (Adic p)

abbrev copies : A ⥤ Discrete ℕ ⥤ A where
  obj X := Discrete.functor (fun _ : ℕ => X)
  map f := Discrete.natTrans (fun _ => f)

def copiesIso : Functor.const (Discrete ℕ) (C := A) ≅ copies :=
  NatIso.ofComponents (fun _ => Discrete.natIso fun _ => Iso.refl _) (by
    intro X Y f
    ext i : 2
    exact (Category.comp_id f).trans (Category.id_comp f).symm)

abbrev powerFunctor : A ⥤ A := copies ⋙ lim

lemma copies_limits : PreservesFiniteLimits copies :=
  preservesFiniteLimits_of_natIso copiesIso
lemma copies_colimits : PreservesFiniteColimits copies :=
  preservesFiniteColimits_of_natIso copiesIso

attribute [local instance] copies_limits copies_colimits

lemma power_add : powerFunctor.Additive :=
  Functor.additive_of_preserves_binary_products _

abbrev coord (X : A) (i : ℕ) : productSpace X ⟶ X := Pi.π (fun _ : ℕ => X) i
abbrev assemble {X Y : A} (f : ℕ → (X ⟶ Y)) : X ⟶ productSpace Y :=
  Pi.lift (f := fun _ : ℕ => Y) f

variable {X Y : A} {p : ℕ}

lemma assemble_coord (f : ℕ → (X ⟶ Y)) (i : ℕ) :
    assemble f ≫ coord Y i = f i := Pi.lift_comp_π _ _

lemma power_coord (f : X ⟶ Y) (i : ℕ) :
    powerFunctor.map f ≫ coord Y i = coord X i ≫ f :=
  limMap_π (copies.map f) ⟨i⟩

def projections (X Y : A) : (X ⟶ productSpace Y) ≃+ (ℕ → (X ⟶ Y)) where
  toFun f i := f ≫ coord Y i
  invFun := assemble
  left_inv f := by apply Pi.hom_ext; intro i; exact assemble_coord _ i
  right_inv f := funext (assemble_coord f)
  map_add' _ _ := funext fun _ => Preadditive.add_comp _ _ _ _ _ _

theorem integral_solid (hp : 2 ≤ p) : IsLightSolid (integral p) :=
  isLightSolid_ihom _ _ (completion_solid (w := fixedBase p) (fun _ => hp))

theorem rational_solid (hp : 2 ≤ p) : IsLightSolid (rational p) :=
  isLightSolid_ihom _ _ (Solid.field_solid _ hp)

theorem series_solid (hp : 2 ≤ p) : IsLightSolid (series p) :=
  isLightSolid_pi_nat _ fun _ => completion_solid (w := fixedBase p) (fun _ => hp)

def nullProbe (h : IsLightSolid X) : (ProdZ ⟶ X) ≃+ Points (cZero X) :=
  let e : (ProdZ ⟶ X) ≃+ (P ⟶ X) :=
    AddEquiv.ofBijective (AddMonoidHom.mk' (fun f => eta ≫ f)
      (fun _ _ => Preadditive.comp_add _ _ _ _ _ _)) (unitSequence_universal h)
  let u : (P ⟶ X) ≃+ (P ⊗ Z ⟶ X) :=
    { toFun := fun f => (ρ_ P).hom ≫ f
      invFun := fun f => (ρ_ P).inv ≫ f
      left_inv := fun f => (ρ_ P).inv_hom_id_assoc f
      right_inv := fun f => (ρ_ P).hom_inv_id_assoc f
      map_add' := fun _ _ => Preadditive.comp_add _ _ _ _ _ _ }
  ((e.trans u).trans ((ihom.adjunction (nullSeqQuotientMod ℤ)).homAddEquiv Z X)).trans
    (pointHom _)

theorem probe_derived (h : IsLightSolid X) :
    SingleHom ProdZ X 0 (Points (cZero X)) :=
  (pure_zero (nullProbe h) (prod_ext h)).single

theorem integral_probe (hp : 2 ≤ p) :
    SingleHom ProdZ (integral p) 0 (Points (cZero (integral p))) :=
  probe_derived (integral_solid hp)

theorem rational_probe (hp : 2 ≤ p) :
    SingleHom ProdZ (rational p) 0 (Points (cZero (rational p))) :=
  probe_derived (rational_solid hp)

end CondensedFrontier
