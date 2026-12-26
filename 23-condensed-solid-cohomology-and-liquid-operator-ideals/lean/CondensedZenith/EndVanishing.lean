import CondensedZenith.EndTriangle
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier
open CondensedApex.Corona CondensedApex.Division CategoryTheory.Abelian
open CondensedDeepExt.Solid hiding coord assemble assemble_coord
open CondensedFrontier.Internal DetectionAPI
namespace CondensedZenith.Endomorphism
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
attribute [local instance] HasDerivedCategory.standard copies_limits copies_colimits power_add
variable {p : ℕ} {X Y : A}

open CondensedAnalytic.LiquidTheory (prod_ext)
local notation "U" => D₀ ProdZ
local notation "NQ" => cZero (corona p)

lemma series_acyclic (hp : 2 ≤ p) (hy : IsLightSolid Y) (hc : Complete p Y) (n : ℕ) :
    Subsingleton (Ext.{0} (series p) Y (n+1)) := by
  have h : Subsingleton (Ext.{0} (powerFunctor.obj Z) Y (n+1)) := prod_ext hy n
  let s := (diagonal_sequence (w := fixedBase p) (fun _ => hp)).map_of_exact powerFunctor
  let e := restrictExt s (orthogonal hc
    (functor_scalar powerFunctor p (local_circle_mul_iso p))) (n+1)
  exact ⟨fun x y => e.injective (h.elim _ _)⟩

lemma integral_acyclic (hp : 2 ≤ p) (hc : Complete p Y) (n : ℕ) :
    Subsingleton (Ext.{0} (integral p) Y (n+1)) := by
  have := integer_sum_projective
  have := Ext.subsingleton_of_projective.{0} integerSum Y n
  let s := (diagonal_sequence (w := fixedBase p) (fun _ => hp)).map_of_exact Null
  let e := restrictExt s (orthogonal hc (functor_scalar Null p (local_circle_mul_iso p))) (n+1)
  exact (e.trans (extSourceIso _ finiteUnit.symm _)).toEquiv.subsingleton

lemma null_solid (hp : 2 ≤ p) : IsLightSolid NQ :=
  isLightSolid_ihom _ _ (corona_solid hp)

theorem null_ext (hp : 2 ≤ p) (n : ℕ) :
    Subsingleton (Ext.{0} (corona p) NQ (n+1)) := by
  have h := null_complete (quotient_complete hp)
  have b := series_acyclic hp (null_solid hp) h
  cases n with
  | zero =>
    have t (x : Ext.{0} (corona p) NQ 1) : x = 0 := by
      obtain ⟨f,rfl⟩ := delta_onto (integral_mono hp) (b 0) x
      exact (delta_zero _ f).mpr (extend_null hp f)
    exact ⟨fun x y => (t x).trans (t y).symm⟩
  | succ n => exact quotient_high (integral_mono hp) n (integral_acyclic hp h n) (b (n+1))

abbrev dual (p : ℕ) (X : A) := (ihom (D₀ X)).obj (D₀ (corona p))

def powerAdjoint (hp : 2 ≤ p) (X : A) (n : ℤ) :
    (U⟦-n⟧ ⟶ dual p X) ≃ ((D₀ X)⟦-n⟧ ⟶ D₀ NQ) :=
  let q := D₀ (corona p)
  let u := (solidAdjunction U).homEquiv (D₀ X) (q⟦n⟧)
  let v := outputShift U q n ≪≫ (shiftFunctor DSolid n).mapIso
    (dualPower _ ≪≫ CondensedFrontier.Tensor.nullHeart (corona_solid hp))
  (back n U _).trans (((Iso.refl U).homCongr (outputShift (D₀ X) q n).symm).trans
    (((solidAdjunction _).homEquiv U _).symm.trans (((β_ _ _).homCongr (Iso.refl _)).trans
      (u.trans (((Iso.refl _).homCongr v).trans (back n _ _).symm)))))

theorem outside (hp : 2 ≤ p) (n : ℤ) (hn : n ≠ 0) :
    Subsingleton (U⟦-n⟧ ⟶ dual p (corona p)) := by
  have h := no_maps (corona_solid hp) (null_solid hp) n (by
    rintro (_ | m) hm
    · exact False.elim (hn hm.symm)
    exact null_ext hp m)
  let e := ((shiftFunctor DSolid (-n)).mapIso (reflectIso _ (corona_solid hp))).homCongr
    (reflectIso _ (null_solid hp))
  exact ((powerAdjoint hp (corona p) n).trans e).injective.subsingleton

end CondensedZenith.Endomorphism
