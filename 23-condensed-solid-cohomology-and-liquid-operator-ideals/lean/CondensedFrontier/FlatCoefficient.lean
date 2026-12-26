import CondensedFrontier.TensorSeries
import FilteredTensorAPI

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory DerivedCategory
open DerivedCondensed.Light SolidDerivedAPI FilteredTensorAPI
open CondensedDeepExt CondensedDeepExt.Solid
namespace CondensedFrontier.Tensor
local notation "A" => LightCondAb
local notation "D" => DerivedCategory A
variable [HasDerivedCategory LightCondAb]

omit [HasDerivedCategory LightCondAb] in
/-- Integer torsion-freeness gives flatness in the ambient category. -/
theorem flat_scale (W : A) (h : ∀ z : ℤ, z ≠ 0 → Mono (z • 𝟙 W)) :
    PreservesFiniteLimits (tensorLeft W) := by
  have := flat_of_mono_scale W h
  exact tensorLeft_preservesFiniteLimits_of_preservesMono _

/-- In all degrees coproducts commute with fixing a solid derived tensor factor. -/
theorem coeff_sums (W : DSolid) (I : Type) (n : ℤ) :
    PreservesColimitsOfShape (Discrete I) (Solid.coeff W n) := by
  have := single_sums I 0
  have := inclusion_sums I
  have := homology_sums I n
  have : Lsolid.IsLeftAdjoint := ⟨_, ⟨derivedReflection⟩⟩
  have : (tensorLeft W).IsLeftAdjoint := ⟨_, ⟨solidAdjunction W⟩⟩
  unfold Solid.coeff Solid.action
  infer_instance

variable (W : A) [PreservesFiniteLimits (tensorLeft W)]

/-- Move a flat left coefficient through the derived monoidal reflector. -/
def coeff_flat (n : ℤ) :
    Solid.coeff (D₀ W) n ≅ tensorLeft W ⋙ G n := by
  let s := singleFunctor A 0
  let e : Lsolid ⋙ tensorLeft (D₀ W) ≅ tensorLeft (s.obj W) ⋙ Lsolid :=
    NatIso.ofComponents (Functor.Monoidal.μIso Lsolid (s.obj W))
      fun f => Functor.LaxMonoidal.μ_natural_right Lsolid (s.obj W) f
  let i : s.obj W ≅ q.obj (byFlat W) := (singleFunctorIsoCompQ A 0).app W
  let a : tensorLeft (s.obj W) ≅ act W :=
    (tensoringLeft D).mapIso i ≪≫ (leftFlat W).symm
  let b : s ⋙ Lsolid ⋙ tensorLeft (D₀ W) ≅ tensorLeft W ⋙ fromHeart :=
    Functor.isoWhiskerLeft s e ≪≫
      Functor.isoWhiskerRight (Functor.isoWhiskerLeft s a ≪≫
        (tensorLeft W).mapDerivedCategorySingleFunctor 0) Lsolid
  exact Functor.isoWhiskerRight b (embedSolid ⋙ homologyFunctor A n)

theorem coeff_positive (X : A) (j : ℤ) (hj : 0 < j) :
    IsZero ((Solid.coeff (D₀ W) j).obj X) :=
  (G_positive (W ⊗ X) j hj).of_iso ((coeff_flat W j).app X)

/-- In degree zero the ordinary reflector gives all small colimits. -/
theorem coeff_preserves {J : Type} [SmallCategory J] :
    PreservesColimitsOfShape J (Solid.coeff (D₀ W) 0) := by
  have aux {E : Type 1} [Category.{1} E] {F : E ⥤ A}
      (hf : PreservesColimitsOfSize.{0,0} F) [F.IsRightAdjoint]
      (e : F.leftAdjoint ⋙ F ≅ G 0) : PreservesColimitsOfShape J (G 0) :=
    preservesColimitsOfShape_of_natIso e
  have := aux preserves ordinary.symm
  exact preservesColimitsOfShape_of_natIso (coeff_flat W 0).symm

end CondensedFrontier.Tensor
