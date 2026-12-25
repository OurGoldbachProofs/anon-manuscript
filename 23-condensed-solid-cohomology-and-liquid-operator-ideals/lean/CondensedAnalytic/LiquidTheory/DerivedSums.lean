import CondensedAnalytic.LiquidTheory.DerivedRoofs
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-! Coproducts in the unbounded derived category of an AB4 category.
Existence uses right fractions, uniqueness uses a left fraction with a
common target followed by the contractible disk argument. -/
noncomputable section
open CategoryTheory Limits DerivedCategory
namespace CondensedAnalytic.LiquidTheory.Roofs

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
  {I : Type*} [HasColimitsOfShape (Discrete I) C] [HasExactColimitsOfShape (Discrete I) C]

variable (X : I → CochainComplex C ℤ)

lemma jointly_zero_chain {Y : CochainComplex C ℤ} (f : (∐ X) ⟶ Y)
    (h : ∀ i, Q.map (Sigma.ι X i) ≫ Q.map f = 0) : Q.map f = 0 := by
  choose T s hs g hg using fun i =>
    via_disk (Sigma.ι X i ≫ f) (by rw [Q.map_comp, h i])
  have := map_sum_iso s hs
  have e : Limits.Sigma.map s ≫ f = Sigma.desc g ≫ out Y := by
    apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_map_assoc, Sigma.ι_comp_desc_assoc, hg]
  apply (cancel_epi (Q.map (Limits.Sigma.map s))).mp
  rw [← Q.map_comp, e, Q.map_comp, out_zero, comp_zero, comp_zero]

lemma jointly_zero {Y : DerivedCategory C} (f : Q.obj (∐ X) ⟶ Y)
    (h : ∀ i, Q.map (Sigma.ι X i) ≫ f = 0) : f = 0 := by
  let e := Q.objObjPreimageIso Y
  obtain ⟨T,g,s,hs,he⟩ := left_fac (f ≫ e.inv)
  have h' : ∀ i, Q.map (Sigma.ι X i) ≫ Q.map g = 0 := by
    intro i
    apply (cancel_mono (inv (Q.map s))).mp
    rw [Category.assoc, ← he, ← Category.assoc, h, zero_comp, zero_comp]
  apply (cancel_mono e.inv).mp
  rw [he, jointly_zero_chain X g h', zero_comp, zero_comp]

lemma jointly_epi {Y : DerivedCategory C} (f g : Q.obj (∐ X) ⟶ Y)
    (h : ∀ i, Q.map (Sigma.ι X i) ≫ f = Q.map (Sigma.ι X i) ≫ g) : f = g := by
  apply sub_eq_zero.mp
  exact jointly_zero X _ (fun i => by rw [Preadditive.comp_sub, h, sub_self])

lemma assemble {Y : DerivedCategory C} (f : ∀ i, Q.obj (X i) ⟶ Y) :
    ∃ g : Q.obj (∐ X) ⟶ Y, ∀ i, Q.map (Sigma.ι X i) ≫ g = f i := by
  let e := Q.objObjPreimageIso Y
  choose T s hs t ht using fun i => right_fac (f i ≫ e.inv)
  have := map_sum_iso s hs
  refine ⟨inv (Q.map (Limits.Sigma.map s)) ≫ Q.map (Sigma.desc t) ≫ e.hom, fun i => ?_⟩
  have sq : Q.map (s i) ≫ Q.map (Sigma.ι X i) =
      Q.map (Sigma.ι T i) ≫ Q.map (Limits.Sigma.map s) := by
    rw [← Q.map_comp, ← Q.map_comp, Sigma.ι_map]
  apply (cancel_epi (Q.map (s i))).mp
  apply (cancel_mono e.inv).mp
  simp only [Category.assoc, reassoc_of% sq, IsIso.hom_inv_id_assoc, Iso.hom_inv_id,
    Category.comp_id, ht]
  rw [← Q.map_comp, Sigma.ι_comp_desc]

def cofan : Cofan (fun i => Q.obj (X i)) :=
  Cofan.mk (Q.obj (∐ X)) (fun i => Q.map (Sigma.ι X i))

def sumIsColimit : IsColimit (cofan X) :=
  Cofan.IsColimit.mk _ (fun s => (assemble X s.inj).choose)
    (fun s i => (assemble X s.inj).choose_spec i)
    (fun s m hm => jointly_epi X m _ (fun i => (hm i).trans ((assemble X s.inj).choose_spec i).symm))

theorem Q_preserves_sums :
    PreservesColimitsOfShape (Discrete I) (Q (C := C)) where
  preservesColimit {F} := by
    let X := F.obj ∘ Discrete.mk
    have : PreservesColimit (Discrete.functor X) (Q (C := C)) :=
      preservesColimit_of_preserves_colimit_cocone (coproductIsCoproduct X)
        ((Cofan.isColimitMapCoconeEquiv Q X _).symm (sumIsColimit X))
    exact preservesColimit_of_iso_diagram _ (Discrete.natIsoFunctor (F := F)).symm

theorem derived_sums : HasColimitsOfShape (Discrete I) (DerivedCategory C) where
  has_colimit F := by
    let X : I → CochainComplex C ℤ := fun i => Q.objPreimage (F.obj ⟨i⟩)
    let e : F ≅ Discrete.functor (fun i => Q.obj (X i)) :=
      Discrete.natIso (fun i => (Q.objObjPreimageIso (F.obj i)).symm)
    have : HasColimit (Discrete.functor (fun i => Q.obj (X i))) :=
      ⟨⟨cofan X, sumIsColimit X⟩⟩
    exact hasColimit_of_iso e

end CondensedAnalytic.LiquidTheory.Roofs
