import CondensedApex.DualTest
import CondensedFrontier.Corona
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier
namespace CondensedApex.Corona
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
open CondensedDeepExt.Solid hiding coord assemble assemble_coord
open CondensedFrontier.Internal DetectionAPI
attribute [local instance] HasDerivedCategory.standard
local notation "I" => (𝟙_ DSolid)
local notation "P₀" => LiquidNullSequence.Free Point
variable {p : ℕ} {X Y : A}

open CategoryTheory.Pretriangulated
local notation "U" => D₀ ProdZ

lemma off (h : IsLightSolid X) (n : ℤ) (hn : n ≠ 0) : Subsingleton (U⟦-n⟧ ⟶ D₀ X) := by
  let hy := CondensedAnalytic.LiquidTheory.power_solid ℕ
  have := no_maps hy h n (by
    rintro (_ | m) hm
    · exact False.elim (hn hm.symm)
    exact CondensedAnalytic.LiquidTheory.prod_ext h m)
  exact ⟨fun _ _ => (((shiftFunctor DSolid (-n)).mapIso powerIso).homCongr (reflectIso _ h)).injective (this.elim _ _)⟩

lemma shift_off (h : IsLightSolid X) (n m : ℤ) (hn : n+m ≠ 0) :
    Subsingleton (U⟦-n⟧ ⟶ (D₀ X)⟦m⟧) := by
  have := off h (n+m) hn
  let e : U⟦-(n+m)⟧ ≅ U⟦-n⟧⟦-m⟧ :=
    (shiftFunctorAdd' DSolid (-n) (-m) (-(n+m)) (by omega)).app _
  exact ((back m (U⟦-n⟧) _).symm.trans (e.symm.homCongr (Iso.refl _))).injective.subsingleton

abbrev sequence (hp : 2 ≤ p) : Triangle DSolid :=
  Lsolid.mapTriangle.obj (short_quotient (integral_mono hp)).singleTriangle

lemma triangle (hp : 2 ≤ p) : sequence hp ∈ distTriang DSolid :=
  Lsolid.map_distinguished _ (short_quotient (integral_mono hp)).singleTriangle_distinguished

lemma inc_test (hp : 2 ≤ p) : Tested (sequence hp).mor₁ := by
  intro n u v h
  by_cases hn : n = 0
  · apply sub_eq_zero.mp
    obtain ⟨a,ha⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ (triangle hp))
      (u-v) (by erw [Preadditive.sub_comp,sub_eq_zero]; exact h)
    have hz : Subsingleton (U⟦-n⟧ ⟶ (sequence hp).invRotate.obj₁) :=
      shift_off (corona_solid hp) n (-1) (by omega)
    exact ha.trans ((congrArg (· ≫ (sequence hp).invRotate.mor₁) (hz.elim a 0)).trans zero_comp)
  exact (off (integral_solid hp) n hn).elim u v

lemma sur_test (hp : 2 ≤ p) (n : ℤ) :
    Function.Surjective (fun u : U⟦-n⟧ ⟶ (sequence hp).obj₂ => u ≫ (sequence hp).mor₂) := by
  intro v
  by_cases hn : n = 0
  · have hz : Subsingleton (U⟦-n⟧ ⟶ (sequence hp).obj₁⟦(1:ℤ)⟧) :=
      shift_off (integral_solid hp) n 1 (by omega)
    obtain ⟨a,ha⟩ := Triangle.coyoneda_exact₃ _ (triangle hp) v (hz.elim _ _)
    exact ⟨a,ha.symm⟩
  exact ⟨0,(off (corona_solid hp) n hn).elim _ _⟩

end CondensedApex.Corona
