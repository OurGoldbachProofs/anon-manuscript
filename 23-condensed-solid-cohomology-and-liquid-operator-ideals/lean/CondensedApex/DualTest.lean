import CondensedApex.ShiftDual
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

local notation "U" => D₀ ProdZ
local notation "S" => I⟦(-1:ℤ)⟧
variable {V W L M : DSolid}

def Tested (f : V ⟶ W) : Prop :=
  ∀ n : ℤ, Function.Injective (fun u : U⟦-n⟧ ⟶ V => u ≫ f)

lemma tested_with {f : V ⟶ W} (h : Tested f) (n : ℤ) (e : L ≅ U⟦-n⟧)
    (u v : L ⟶ V) (a : u ≫ f = v ≫ f) : u = v :=
  (cancel_epi e.inv).mp (h n (by
    change (e.inv ≫ u) ≫ f = (e.inv ≫ v) ≫ f
    rw [Category.assoc,Category.assoc,a]))

lemma pull_test {f : V ⟶ W} (h : Tested (premap f M)) (n : ℤ) (e : L ≅ U⟦-n⟧)
    (u v : W ⊗ L ⟶ M) (a : (f ▷ L) ≫ u = (f ▷ L) ≫ v) : u = v := by
  apply ((solidAdjunction W).homEquiv L M).injective
  apply tested_with h n e
  rw [← premap_spec,← premap_spec,a]

lemma pull_shift {f : V ⟶ W} (h : Tested (premap f M)) (n : ℤ)
    (u v : W ⊗ U⟦-n⟧ ⟶ M⟦(1:ℤ)⟧)
    (a : (f ▷ U⟦-n⟧) ≫ u = (f ▷ U⟦-n⟧) ≫ v) : u = v := by
  let L := U⟦-n⟧
  let e : L ⊗ S ≅ U⟦-(n+1)⟧ :=
    moveR L (-1) ≪≫ ((shiftFunctorAdd' DSolid (-n) (-1) (-(n+1)) (by omega)).app U).symm
  apply faithful_down
  apply (cancel_mono (shift_cancel M).hom).mp
  apply (cancel_epi (α_ W L S).inv).mp
  apply pull_test h (n+1) e
  rw [← Category.assoc,← Category.assoc (f ▷ (L ⊗ S)),associator_inv_naturality_left,
    Category.assoc,Category.assoc,← Category.assoc (f ▷ L ▷ S),
    ← Category.assoc (f ▷ L ▷ S),← comp_whiskerRight,← comp_whiskerRight]
  exact congrArg (fun m => (α_ V L S).inv ≫ (m ▷ S) ≫ (shift_cancel M).hom) a

lemma pull_prev {f : V ⟶ W} (h : Tested (premap f M)) (n : ℤ)
    (u v : W⟦(-1:ℤ)⟧ ⊗ U⟦-n⟧ ⟶ M)
    (a : (f⟦(-1:ℤ)⟧' ▷ U⟦-n⟧) ≫ u = (f⟦(-1:ℤ)⟧' ▷ U⟦-n⟧) ≫ v) : u = v := by
  let F := tensorRight (U⟦-n⟧)
  let _ := (solidRight (U⟦-n⟧)).shift
  let e := F.commShiftIso (-1:ℤ)
  apply (cancel_epi (e.inv.app W)).mp
  apply (back 1 (F.obj W) M).injective
  apply pull_shift h n
  let adj := (shiftEquiv DSolid (1:ℤ)).symm.toAdjunction
  change F.map f ≫ adj.homEquiv _ _ _ = F.map f ≫ adj.homEquiv _ _ _
  erw [← adj.homEquiv_naturality_left,← adj.homEquiv_naturality_left]
  have he : (F.map f)⟦(-1:ℤ)⟧' ≫ e.inv.app W = e.inv.app V ≫ F.map (f⟦(-1:ℤ)⟧') :=
    e.inv.naturality f
  change F.map (f⟦(-1:ℤ)⟧') ≫ u = F.map (f⟦(-1:ℤ)⟧') ≫ v at a
  apply congrArg
  change (F.map f)⟦(-1:ℤ)⟧' ≫ _ = (F.map f)⟦(-1:ℤ)⟧' ≫ _
  exact (Category.assoc _ _ u).symm.trans ((congrArg (· ≫ u) he).trans
    ((Category.assoc _ _ _).trans ((congrArg (e.inv.app V ≫ ·) a).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ v) he.symm).trans (Category.assoc _ _ _))))))

end CondensedApex.Corona
