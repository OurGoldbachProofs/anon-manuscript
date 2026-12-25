import CondensedDeepExt.TensorRows

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory CategoryTheory.Pretriangulated
open DerivedCondensed.Light SolidDerivedAPI
open LiquidNullSequence CondensedDeep CondensedAnalytic.LiquidTheory
namespace CondensedDeepExt.Solid
local notation "A" => LightCondAb
local notation "D" => DerivedCategory A
local notation "Z" => (𝟙_ LightCondAb)


local notation "U" => ProdZ
local notation "Fr" => LiquidNullSequence.Free
variable {X : A} {F : A ⥤ A}

def entries (T : A) (e : F.obj Z ≅ X) (g : T ⟶ F.obj U) (i : ℕ) :=
  reads F T g i ≫ e.hom

lemma entries_bijective (h : ReadsAll F) (T : A) (e : F.obj Z ≅ X) :
    Function.Bijective (entries T e) := by
  constructor
  · intro u v huv
    apply (h T).1
    exact funext fun i => (cancel_mono e.hom).mp (congrFun huv i)
  intro f
  obtain ⟨g,hg⟩ := (h T).2 (fun i => f i ≫ e.inv)
  refine ⟨g, funext fun i => ?_⟩
  rw [entries,hg,Category.assoc,Iso.inv_hom_id,Category.comp_id]

lemma carry_iso (h : ReadsAll F) (e : F.obj Z ≅ X) (d : U ⟶ U)
    (a : ∀ T : LightProfinite.{0}, (ℕ → (Fr T ⟶ X)) → (ℕ → (Fr T ⟶ X)))
    (ha : ∀ T, Function.Bijective (a T))
    (hd : ∀ T (g : Fr T ⟶ F.obj U), entries _ e (g ≫ F.map d) = a T (entries _ e g)) :
    IsIso (F.map d) := by
  apply SolidDerivedAPI.iso_of_free_tests
  intro T
  apply (CategoryTheory.isIso_iff_bijective _).mpr
  change Function.Bijective (fun g : Fr T ⟶ F.obj U => g ≫ F.map d)
  have hb := entries_bijective h (Fr T) e
  rw [← Function.Bijective.of_comp_iff' hb]
  have he : entries (Fr T) e ∘ (fun g : Fr T ⟶ F.obj U => g ≫ F.map d) =
      a T ∘ entries (Fr T) e := funext (hd T)
  rw [he]
  exact (ha T).comp hb

lemma tower_iso [F.Additive] (h : ReadsAll F) (e : F.obj Z ≅ X) {v : ℕ → ℕ}
    (ha : ∀ T : LightProfinite.{0}, Function.Bijective
      (fun a : ℕ → (Fr T ⟶ X) => fun i => a i - v i • a (i+1))) :
    IsIso (F.map (tower v)) := by
  apply carry_iso h e _ _ ha
  intro T g
  funext i
  unfold entries reads
  rw [Category.assoc g (F.map _) (F.map _),← F.map_comp,tower_proj]
  simp only [Category.assoc,Functor.map_sub,Functor.map_nsmul,Preadditive.sub_comp,
    Preadditive.nsmul_comp,Preadditive.comp_sub,Preadditive.comp_nsmul]

lemma radix_iso [F.Additive] (h : ReadsAll F) (e : F.obj Z ≅ X) (p : ℕ)
    (ha : ∀ T : LightProfinite.{0}, Function.Bijective
      (fun a : ℕ → (Fr T ⟶ X) => fun i => (if i = 0 then 0 else a (i-1)) - p • a i)) :
    IsIso (F.map (radix (fun _ => p))) := by
  apply carry_iso h e _ _ ha
  intro T g
  funext i
  unfold entries reads
  rw [Category.assoc g (F.map _) (F.map _),← F.map_comp,radix,Category.assoc _ (tower _) _,tower_proj,Preadditive.comp_sub,
    Preadditive.comp_nsmul,right_succ]
  cases i with
  | zero => simp [CondensedAnalytic.LiquidTheory.right_zero]
  | succ i => simp [right_succ,Functor.map_sub,Preadditive.sub_comp]

end CondensedDeepExt.Solid
