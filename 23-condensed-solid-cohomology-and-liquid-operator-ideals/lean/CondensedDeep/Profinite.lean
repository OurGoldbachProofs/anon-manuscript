import CondensedDeep.Factorization

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open MonoidalCategory LiquidNullSequence DerivedCondensed.Light
open CondensedAnalytic.LiquidTheory
namespace CondensedDeep

variable {M X Y : LightCondAb}

/-- Splitting criterion, with vanishing tested separately on the two summands. -/
lemma split_ext {B : LightCondAb} {n : ℕ}
    (i : X ⟶ Y) (a : Y ⟶ X) (j : X ⟶ B) (b : B ⟶ X)
    (h : i ≫ a + j ≫ b = 𝟙 X)
    (ha : ∀ e : Ext.{0} X M n, (Ext.mk₀ a).comp e (zero_add n) = 0)
    (hb : Subsingleton (Ext.{0} B M n)) : Subsingleton (Ext.{0} X M n) := by
  have he (e : Ext.{0} X M n) : e = 0 := by
    have hz : (Ext.mk₀ b).comp e (zero_add n) = 0 := hb.elim _ _
    conv_lhs => rw [← Ext.mk₀_id_comp e]
    rw [← h, Ext.mk₀_add, Ext.add_comp, ← Ext.mk₀_comp_mk₀_assoc,
      ← Ext.mk₀_comp_mk₀_assoc j, ha, hz, Ext.comp_zero, Ext.comp_zero, add_zero]
  exact ⟨fun x y => (he x).trans (he y).symm⟩

theorem ext_measure_zero (T : LightProfinite.{0}) (hm : IsLightSolid M) (n : ℕ) :
    Subsingleton (Ext.{0} (measure T) M (n+1)) := by
  obtain ⟨i,a,j,b,e⟩ := measure_factor T
  have := point_projective
  exact split_ext i a j b e (fun _ => (prod_ext hm n).elim _ _)
    (Ext.subsingleton_of_projective _ _ _)

/-- Higher cohomology vanishes on the original free object as well.
The injectivity below uses the shift over the whole parameter T. -/
theorem ext_light_free_zero (T : LightProfinite.{0}) (hm : IsLightSolid M) (n : ℕ) :
    Subsingleton (Ext.{0} (Fr T) M (n+1)) := by
  obtain ⟨i,a,u,v,j,b,h,e⟩ := compact_factor T
  have := point_projective
  refine split_ext i a j b e ?_ (Ext.subsingleton_of_projective _ _ _)
  intro x
  have : Projective P := projective_of_internal (nullSeqQuotientMod ℤ)
  have hv : (Ext.mk₀ v).comp x (zero_add _) = 0 :=
    (Ext.subsingleton_of_projective P M n).elim _ _
  apply (isLightSolid_ext_bijective hm (Fr T) (n+1)).injective
  change (Ext.mk₀ (difference ▷ Fr T)).comp ((Ext.mk₀ a).comp x _) _ =
    (Ext.mk₀ (difference ▷ Fr T)).comp 0 _
  rw [Ext.mk₀_comp_mk₀_assoc, h, ← Ext.mk₀_comp_mk₀_assoc, hv, Ext.comp_zero, Ext.comp_zero]

/-- The actual reflection unit induces the comparison, in every degree. -/
theorem dirac_ext_bijective (T : LightProfinite.{0}) (hm : IsLightSolid M) (n : ℕ) :
    Function.Bijective (fun e : Ext.{0} (measure T) M n =>
      (Ext.mk₀ (diracMap T)).comp e (zero_add n)) := by
  cases n with
  | zero =>
    refine bijective_via Ext.homEquiv₀ Ext.homEquiv₀ ?_ (dirac_universal T hm)
    intro x
    obtain ⟨f,rfl⟩ := (Ext.mk₀_bijective _ _).surjective x
    rw [Ext.mk₀_comp_mk₀]
    exact (Ext.homEquiv₀.apply_symm_apply _).trans
      (congrArg (diracMap T ≫ ·) (Ext.homEquiv₀.apply_symm_apply f).symm)
  | succ n =>
    exact ⟨fun _ _ _ => (ext_measure_zero T hm n).elim _ _,
      fun _ => ⟨0,(ext_light_free_zero T hm n).elim _ _⟩⟩

/-- The canonical evaluation on T, without any choice of a basis. -/
def hom_measure_sections (T : LightProfinite.{0}) (hm : IsLightSolid M) :
    (measure T ⟶ M) ≃+ M.obj.obj (Opposite.op T) :=
  (AddEquiv.ofBijective (AddMonoidHom.mk' (fun f : measure T ⟶ M => diracMap T ≫ f)
    (fun f g => by rw [Preadditive.comp_add])) (dirac_universal T hm)).trans
      (freeSectionEquiv T M)

def hom_measure_discrete (T : LightProfinite.{0}) (A : Type) [AddCommGroup A] :
    (measure T ⟶ disc A) ≃+ LocallyConstant T A :=
  hom_measure_sections T (disc_solid A)

end CondensedDeep
