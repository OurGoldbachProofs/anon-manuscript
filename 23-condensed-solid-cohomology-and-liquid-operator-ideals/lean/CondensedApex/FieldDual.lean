import CondensedApex.LocalDual
import CondensedFrontier.Separation
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier
namespace CondensedApex.Field
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
open CondensedDeepExt.Solid hiding coord assemble assemble_coord
open CondensedFrontier.Internal DetectionAPI
attribute [local instance] HasDerivedCategory.standard
local notation "I" => (𝟙_ DSolid)
local notation "P₀" => LiquidNullSequence.Free Point
variable {p : ℕ} {X Y : A}
open CategoryTheory.Abelian CondensedFrontier.Tensor CondensedApex.Corona

def adic_field (hp : 2 ≤ p) :
    (ihom (D₀ (Adic p))).obj (D₀ (LocalField p)) ≅ D₀ (LocalField p) :=
  scalarDual (fromHeart.map (diagonal (fixedBase p))) baseIso
    ((covanish _ (diagonal_sequence (w := fixedBase p) (fun _ => hp))).mp (adic_zero hp))
    ((covanish _ (diagonal_sequence (w := fixedBase p) (fun _ => hp))).mp (local_kill hp))

def series_field (hp : 2 ≤ p) :
    (ihom (D₀ (series p))).obj (D₀ (LocalField p)) ≅ D₀ (rational p) :=
  changeInput (seriesTensor hp).symm _ ≪≫ reassocDual _ _ _ ≪≫
    (ihom _).mapIso (adic_field hp) ≪≫ dualPower _ ≪≫ nullHeart (field_solid p hp)

def local_field (hp : 2 ≤ p) :
    (ihom (D₀ (disc (Loc p)))).obj (D₀ (LocalField p)) ≅ D₀ (LocalField p) :=
  scalarDual (fromHeart.map (localUnit p)) baseIso
    (loc_tensor_invert hp _ (scalar_map (discrete_mul_iso (loc_mul hp))))
    (loc_tensor_invert hp _ (scalar_map (local_mul_iso hp)))

def vector_dual (hp : 2 ≤ p) :
    (ihom (D₀ (rational p))).obj (D₀ (LocalField p)) ≅
      (ihom (D₀ (integral p))).obj (D₀ (LocalField p)) :=
  changeInput ((invert_integral hp).symm ≪≫ β_ _ _) _ ≪≫ reassocDual _ _ _ ≪≫
    (ihom _).mapIso (local_field hp)

theorem corona_zero (hp : 2 ≤ p) : Subsingleton (corona p ⟶ LocalField p) := by
  have z (u : corona p ⟶ LocalField p) : u = 0 := by
    have h := (local_exact_h p).exact
    have := (local_exact_h p).mono_f
    have a : u ≫ localToD p = 0 := (corona_discrete hp).elim _ _
    rw [← h.lift_f u a, (corona_hom hp).elim (h.lift u a) 0, zero_comp]
  exact ⟨fun _ _ => (z _).trans (z _).symm⟩

def induced (p : ℕ) (n : ℕ) : Ext.{0} (corona p) (Adic p) n →+
    Ext.{0} (corona p) (LocalField p) n :=
  (Ext.mk₀ (localFromH p)).postcomp _ (add_zero n)

theorem injects (hp : 2 ≤ p) : Function.Injective (induced p 1) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a h
  obtain ⟨v,hv⟩ := Ext.covariant_sequence_exact₁ (corona p) (local_exact_h p) a h (zero_add 1)
  have := zero_degree (corona_discrete (B := Primary p) hp)
  rw [← hv,Subsingleton.elim v 0,Ext.zero_comp]

theorem nonzero (hp : 2 ≤ p) : Nontrivial (Ext.{0} (corona p) (LocalField p) 1) :=
  have := corona_nonzero hp
  (injects hp).nontrivial

end CondensedApex.Field
