import CondensedApex.Division
import CondensedFrontier.InternalDual
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier
namespace CondensedApex.Division
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)

open CondensedDeepExt.Solid CategoryTheory.Abelian CondensedFrontier.Internal DetectionAPI
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts HasDerivedCategory.standard
variable {p d : ℕ}

def extBlock (p d n : ℕ) :
    Ext.{0} (block (Adic p) d) (Adic p) n ≃+
      (Fin d → Ext.{0} (Adic p) (Adic p) n) :=
  Ext.biproductAddEquiv (biproduct.isBilimit (windows (Adic p) d)) _ _

theorem external_dual (hp : 2 ≤ p) (g : Fin d → (Adic p ⟶ Adic p)) :
    SingleHom (cokernel (distinguished g)) (Adic p) 0 (Fin d → Points (Adic p)) := by
  apply PureExt.single
  apply pure_move (extSourceIso (Adic p) (division hp g))
  constructor
  · exact ⟨(extBlock p d 0).trans
      (AddEquiv.piCongrRight fun _ => Ext.addEquiv₀.trans (adic_end hp))⟩
  rintro (_ | n) hn
  · exact False.elim (hn rfl)
  have := adic_self_ext hp n
  exact (extBlock p d (n+1)).toEquiv.subsingleton

variable {X : A} {W V : DSolid}

lemma finite_out (F : A ⥤ DSolid) [F.Additive] (d : ℕ) (X : A) (V : DSolid) :
    Function.Bijective (fun f : F.obj (block X d) ⟶ V => fun i =>
      F.map (biproduct.ι (windows X d) i) ≫ f) := by
  let b := windows X d
  have e : (∑ i, F.map (biproduct.π b i) ≫ F.map (biproduct.ι b i)) = 𝟙 _ := by
    simp only [← F.map_comp,← F.map_sum,biproduct.total,F.map_id]
  constructor
  · intro u v h
    rw [← Category.id_comp u,← Category.id_comp v,← e,
      Preadditive.sum_comp,Preadditive.sum_comp]
    apply Finset.sum_congr rfl
    intro i _
    rw [Category.assoc,Category.assoc]
    exact congrArg (F.map (biproduct.π b i) ≫ ·) (congrFun h i)
  intro u
  refine ⟨∑ i, F.map (biproduct.π b i) ≫ u i, funext fun i => ?_⟩
  change F.map (biproduct.ι b i) ≫ _ = _
  rw [Preadditive.comp_sum,Finset.sum_eq_single i]
  · rw [← Category.assoc,← F.map_comp,biproduct.ι_π_self,F.map_id,Category.id_comp]
  · intro j _ h
    rw [← Category.assoc,← F.map_comp,biproduct.ι_π,dite_eq_right h.symm,F.map_zero,zero_comp]
  · simp

lemma finite_in (F : A ⥤ DSolid) [F.Additive] (d : ℕ) (X : A) (V : DSolid) :
    Function.Bijective (fun f : V ⟶ F.obj (block X d) => fun i =>
      f ≫ F.map (biproduct.π (windows X d) i)) := by
  let b := windows X d
  have e : (∑ i, F.map (biproduct.π b i) ≫ F.map (biproduct.ι b i)) = 𝟙 _ := by
    simp only [← F.map_comp,← F.map_sum,biproduct.total,F.map_id]
  constructor
  · intro u v h
    rw [← Category.comp_id u,← Category.comp_id v,← e,
      Preadditive.comp_sum,Preadditive.comp_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Category.assoc,← Category.assoc]
    exact congrArg (· ≫ F.map (biproduct.ι b i)) (congrFun h i)
  intro u
  refine ⟨∑ i, u i ≫ F.map (biproduct.ι b i), funext fun i => ?_⟩
  change _ ≫ F.map (biproduct.π b i) = _
  rw [Preadditive.sum_comp,Finset.sum_eq_single i]
  · rw [Category.assoc,← F.map_comp,biproduct.ι_π_self,F.map_id,Category.comp_id]
  · intro j _ h
    rw [Category.assoc,← F.map_comp,biproduct.ι_π,dite_eq_right h,F.map_zero,comp_zero]
  · simp

def dualCoordinate (hp : 2 ≤ p) (i : Fin d) :
    (ihom (D₀ (block (Adic p) d))).obj (target hp) ⟶ D₀ (Adic p) :=
  premap (fromHeart.map (biproduct.ι (windows (Adic p) d) i)) _ ≫
    (dualAdic hp).hom ≫ (reflectIso _ _).inv

lemma dual_reads (hp : 2 ≤ p) (d : ℕ) (V : DSolid) :
    Function.Bijective (fun f : V ⟶ (ihom (D₀ (block (Adic p) d))).obj (target hp) =>
      fun i : Fin d => f ≫ dualCoordinate hp i) := by
  let e := dualAdic hp ≪≫ (reflectIso _ _).symm
  let a := (solidAdjunction (D₀ (Adic p))).homEquiv V (target hp)
  apply bij_square _ _ ((solidAdjunction _).homEquiv V (target hp))
    (Equiv.piCongrRight fun _ => a.trans ((Iso.refl V).homCongr e)) _
    (finite_out (fromHeart ⋙ tensorRight V) d (Adic p) (target hp))
  intro f
  funext i
  change (Iso.refl V).homCongr e (a ((fromHeart.map _ ▷ V) ≫ f)) = _ ≫ _
  rw [Iso.homCongr_apply,Iso.refl_inv,Category.id_comp]
  unfold a
  rw [premap_spec,Category.assoc]
  rfl

def selfDual (hp : 2 ≤ p) (d : ℕ) :
    (ihom (D₀ (block (Adic p) d))).obj (target hp) ≅ D₀ (block (Adic p) d) := by
  let h := (finite_in fromHeart d (Adic p) ((ihom (D₀ (block (Adic p) d))).obj (target hp))).2 (dualCoordinate hp)
  let f := h.choose
  have hf := h.choose_spec
  have hi : IsIso f := by
    apply (isIso_iff_yoneda_map_bijective _).mpr
    intro V
    rw [← Function.Bijective.of_comp_iff' (finite_in fromHeart d (Adic p) V)]
    convert dual_reads hp d V using 1
    funext u i
    change (u ≫ f) ≫ fromHeart.map (biproduct.π (windows (Adic p) d) i) = u ≫ dualCoordinate hp i
    rw [Category.assoc]
    exact congrArg (u ≫ ·) (congrFun hf i)
  exact asIso f

def internal_dual (hp : 2 ≤ p) (g : Fin d → (Adic p ⟶ Adic p)) :
    (ihom (D₀ (cokernel (distinguished g)))).obj (target hp) ≅ D₀ (block (Adic p) d) :=
  changeInput (fromHeart.mapIso (division hp g)) _ ≪≫ selfDual hp d

end CondensedApex.Division
