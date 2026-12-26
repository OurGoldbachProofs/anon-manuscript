import CondensedApex.SelfCone
import CondensedApex.QuotientTest
import CondensedApex.Intertwine
import CondensedApex.Disjoint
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

def internalCorona (hp : 2 ≤ p) :
    (ihom (D₀ (corona p))).obj (D₀ (Adic p)) ≅ (D₀ (corona p))⟦(-1:ℤ)⟧ :=
  let e := (compare_cone (M := D₀ (Adic p)) (sequence hp) (triangle hp)
    (opposite hp) (forward hp) (compatible hp) (inc_test hp) (sur_test hp)).some
  ((shiftFunctorCompIsoId DSolid (1:ℤ) (-1) (by decide)).app _).symm ≪≫
    (shiftFunctor DSolid (-1:ℤ)).mapIso e.symm

abbrev atQ (hp : 2 ≤ p) := C (corona p) (corona_solid hp)

def corona_heart (hp : 2 ≤ p) :
    (ihom (atQ hp)).obj (target hp) ≅ (atQ hp)⟦(-1:ℤ)⟧ :=
  changeInput (reflectIso _ _).symm _ ≪≫
    (ihom _).mapIso (reflectIso _ _).symm ≪≫ internalCorona hp ≪≫
    (shiftFunctor DSolid (-1:ℤ)).mapIso (reflectIso _ _)

def dualMixed (X Y V : DSolid) :
    (ihom X).obj ((ihom Y).obj V) ≅ (ihom Y).obj ((ihom X).obj V) :=
  (reassocDual Y X V).symm ≪≫ changeInput (β_ _ _) _ ≪≫ reassocDual X Y V

def corona_integral (hp : 2 ≤ p) :
    (ihom (D₀ (corona p))).obj (D₀ (integral p)) ≅
      (D₀ (cZero (corona p)))⟦(-1:ℤ)⟧ :=
  let q := D₀ (corona p)
  let h := D₀ (Adic p)
  let u := D₀ ProdZ
  (ihom q).mapIso (rev hp) ≪≫ (reassocDual _ _ h).symm ≪≫
    changeInput ((β_ _ _) ≪≫ Local.corona_power hp) h ≪≫ reassocDual q u h ≪≫
    (ihom u).mapIso (internalCorona hp) ≪≫ outputShift u q (-1) ≪≫
    (shiftFunctor DSolid (-1:ℤ)).mapIso (dualPower q ≪≫ Tensor.nullHeart (corona_solid hp))

def corona_series (hp : 2 ≤ p) :
    (ihom (D₀ (corona p))).obj (D₀ (series p)) ≅
      (family (D₀ (corona p)))⟦(-1:ℤ)⟧ :=
  let q := D₀ (corona p)
  let h := D₀ (Adic p)
  let s := D₀ integerSum
  let e : D₀ (series p) ≅ family h := (forward hp) ≪≫
    @asIso _ _ _ _ _ (gen_iso hp)
  (ihom q).mapIso e ≪≫ dualMixed q s h ≪≫ (ihom s).mapIso (internalCorona hp) ≪≫
    outputShift s q (-1)

theorem series_product (p : ℕ) (V : DSolid) :
    Function.Bijective (fun x : V ⟶ family (D₀ (corona p)) =>
      fun i => x ≫ sumProjection (D₀ (corona p)) i) :=
  sum_represented _ _

end CondensedApex.Corona
