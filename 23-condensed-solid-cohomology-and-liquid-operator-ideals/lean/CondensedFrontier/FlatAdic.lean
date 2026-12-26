import CondensedFrontier.FlatCoefficient

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory DerivedCategory
open DerivedCondensed.Light SolidDerivedAPI
open LiquidNullSequence CondensedDeep CondensedDeepExt CondensedDeepExt.Solid
namespace CondensedFrontier.Tensor
local notation "A" => LightCondAb
variable {p : ℕ}

/-- Test torsion via the embedding of the adic integers in the field. -/
lemma adic_scale (hp : Nat.Prime p) (z : ℤ) (hz : z ≠ 0) :
    Mono (z • 𝟙 (Adic p)) := by
  have : Mono (localFromH p) := (local_exact_h p).mono_f
  apply Preadditive.mono_of_cancel_zero
  intro X g h
  rw [Preadditive.comp_zsmul,Category.comp_id] at h
  apply (cancel_mono (localFromH p)).mp
  apply (hom_scale_of_iso X (local_scalar_iso hp (Int.natAbs_ne_zero.mpr hz))).injective
  dsimp only
  rw [← Preadditive.nsmul_comp,natAbs_nsmul_eq_zero.mpr h,zero_comp,smul_zero]

theorem adic_image_flat (hp : Nat.Prime p) (F : A ⥤ A) [F.Additive]
    [F.PreservesMonomorphisms] : PreservesFiniteLimits (tensorLeft (F.obj (Adic p))) := by
  apply flat_scale
  intro z hz
  have := adic_scale hp z hz
  have hm := F.map_mono (z • 𝟙 (Adic p))
  rwa [Functor.map_zsmul,F.map_id] at hm

theorem integral_flat (hp : Nat.Prime p) :
    PreservesFiniteLimits (tensorLeft (integral p)) :=
  adic_image_flat hp Null

theorem series_flat (hp : Nat.Prime p) :
    PreservesFiniteLimits (tensorLeft (series p)) := by
  have := copies_limits
  have := power_add
  exact adic_image_flat hp powerFunctor

variable [HasDerivedCategory A]

def adic_pair (hp : Nat.Prime p) :
    (Solid.coeff (D₀ (Adic p)) 0).obj (Adic p) ≅ Adic p :=
  (embedSolid ⋙ homologyFunctor A 0).mapIso (adicSquare hp.two_le ≪≫
    reflectIso _ (completion_solid (w := fixedBase p) (fun _ => hp.two_le))) ≪≫
      (singleFunctorCompHomologyFunctorIso A 0).app _

end CondensedFrontier.Tensor
