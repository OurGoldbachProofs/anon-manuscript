import CondensedApex.CoronaDual
import CondensedApex.FieldExt
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier
namespace CondensedApex.Vector
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
open CategoryTheory.Abelian
open CondensedDeepExt.Solid hiding coord assemble assemble_coord
open CondensedFrontier.Internal DetectionAPI
attribute [local instance] HasDerivedCategory.standard copies_limits copies_colimits power_add
local notation "U" => D₀ ProdZ
local notation "H" => ProfiniteIntegers
variable {X Y : A} {w : ℕ → ℕ}
open CondensedFrontier.Tensor CondensedApex.Corona
local notation "R" => D₀ (disc ℚ)

local notation "D" => disc RatModInt
variable {p : ℕ}

open CondensedApex.Field CondensedApex.Division

def underlying (hp : 2 ≤ p) :
    (ihom U).obj ((ihom (D₀ (rational p))).obj (D₀ (LocalField p))) ≅
      (ihom (D₀ (integral p))).obj (D₀ (rational p)) :=
  (ihom U).mapIso (vector_dual hp) ≪≫ dualMixed _ _ _ ≪≫
    (ihom _).mapIso (dualPower _ ≪≫ nullHeart (field_solid p hp))

abbrev object (p : ℕ) := (ihom (D₀ (rational p))).obj (D₀ (LocalField p))

def probe (hp : 2 ≤ p) (n : ℕ) :
    (U ⟶ (object p)⟦(n:ℤ)⟧) ≃ Ext.{0} (integral p) (rational p) n :=
  let a := (ρ_ U).symm.homCongr (Iso.refl ((object p)⟦(n:ℤ)⟧))
  let b := (solidAdjunction U).homEquiv (𝟙_ DSolid) ((object p)⟦(n:ℤ)⟧)
  let c := outputShift U (object p) (n:ℤ) ≪≫ (shiftFunctor DSolid (n:ℤ)).mapIso (underlying hp)
  ((a.trans b).trans ((Iso.refl _).homCongr c)).trans
    (Field.compare (integral_solid hp) (rational_solid hp) n).symm

def endos (hp : 2 ≤ p) : (integral p ⟶ integral p) ≃+ (ℕ → Points (integral p)) :=
  AddEquiv.ofBijective (AddMonoidHom.mk' (fun f i => (basis i ≫ generators p) ≫ f)
    (fun _ _ => funext fun _ => Preadditive.comp_add _ _ _ _ _ _))
    (dense hp (null_complete (adic_complete hp)))

def matrix (hp : 2 ≤ p) :
    Inversion p (ℕ → Points (integral p)) (integral p ⟶ rational p) := by
  let a := endos hp
  let t := Null.map (localFromH p)
  let b := AddMonoidHom.mk' (fun f : integral p ⟶ integral p => f ≫ t)
    (fun _ _ => Preadditive.add_comp _ _ _ _ _ _)
  let h := (local_exact_h p).map_of_exact Null
  have hm : Mono t := h.mono_f
  have := h.mono_f
  refine ⟨b.comp a.symm.toAddMonoidHom,?_,?_,
    hom_scale_of_iso _ (functor_scalar Null p (local_mul_iso hp))⟩
  · exact fun _ _ k => a.symm.injective ((cancel_mono t).mp k)
  intro f
  let e : disc (Terms (Primary p)) ≅ cZero (disc (Primary p)) :=
    @asIso _ _ _ _ _ (finite_iso _)
  obtain ⟨i,hi⟩ := bounded (null_complete (adic_complete hp))
    (f ≫ Null.map (localToD p) ≫ e.inv)
  have hz : (p^i • f) ≫ Null.map (localToD p) = 0 := by
    apply (cancel_mono e.inv).mp
    rw [zero_comp,Category.assoc,Preadditive.nsmul_comp]
    exact hi
  let u := h.exact.lift _ hz
  refine ⟨i,a u,?_⟩
  change a.symm (a u) ≫ t = _
  rw [a.symm_apply_apply]
  exact h.exact.lift_f _ hz

end CondensedApex.Vector
