import CondensedFrontier.InternalDual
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

variable {V W M : DSolid}
local notation "S" => I⟦(-1:ℤ)⟧
local notation "R" => I⟦(1:ℤ)⟧

def moveR (X : DSolid) (i : ℤ) : X ⊗ I⟦i⟧ ≅ X⟦i⟧ :=
  let _ := (solidLeft X).shift
  ((tensorLeft X).commShiftIso i).app I ≪≫ (shiftFunctor DSolid i).mapIso (ρ_ X)

def moveL (X : DSolid) (i : ℤ) : I⟦i⟧ ⊗ X ≅ X⟦i⟧ :=
  β_ _ _ ≪≫ moveR X i

def shift_cancel (X : DSolid) : X⟦(1:ℤ)⟧ ⊗ S ≅ X :=
  moveR _ _ ≪≫ (shiftFunctorCompIsoId DSolid (1:ℤ) (-1) (by decide)).app X

def suspendEquiv : DSolid ≌ DSolid :=
  let u : R ⊗ S ≅ I := shift_cancel I
  let v : S ⊗ R ≅ I := (β_ _ _) ≪≫ u
  CategoryTheory.Equivalence.mk (tensorLeft S) (tensorLeft R)
    ((leftUnitorNatIso DSolid).symm ≪≫ (tensoringLeft DSolid).mapIso u.symm ≪≫
      tensorLeftTensor _ _)
    ((tensorLeftTensor _ _).symm ≪≫ (tensoringLeft DSolid).mapIso v ≪≫
      leftUnitorNatIso DSolid)

def reassocDual (X Y V : DSolid) :
    (ihom (X ⊗ Y)).obj V ≅ (ihom Y).obj ((ihom X).obj V) :=
  ((solidAdjunction _).rightAdjointUniq
    (((solidAdjunction Y).comp (solidAdjunction X)).ofNatIsoLeft
      (tensorLeftTensor _ _).symm)).app _

def outputShift (X Y : DSolid) (n : ℤ) :
    (ihom X).obj (Y⟦n⟧) ≅ ((ihom X).obj Y)⟦n⟧ :=
  let _ := (solidLeft X).shift
  let _ := (solidAdjunction X).rightAdjointCommShift ℤ
  ((ihom X).commShiftIso n).app _

def inputShift (X Y : DSolid) :
    (ihom (X⟦(-1:ℤ)⟧)).obj Y ≅ ((ihom X).obj Y)⟦(1:ℤ)⟧ :=
  let e : (ihom S).obj Y ≅ R ⊗ Y :=
    ((solidAdjunction S).rightAdjointUniq suspendEquiv.toAdjunction).app _
  changeInput (moveL X (-1)).symm Y ≪≫ reassocDual S X Y ≪≫
    (ihom X).mapIso (e ≪≫ moveL _ 1) ≪≫ outputShift X Y 1

lemma faithful_down (u v : V ⟶ W) (e : u ▷ S = v ▷ S) : u = v := by
  have h : S ◁ u = S ◁ v := by
    apply (cancel_epi (β_ V S).hom).mp
    rw [← BraidedCategory.braiding_naturality_left,← BraidedCategory.braiding_naturality_left,e]
  exact suspendEquiv.functor.map_injective h

end CondensedApex.Corona
