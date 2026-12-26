import CondensedFrontier.Detection
import CondensedFrontier.Dual

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory DerivedCategory
open DerivedCondensed.Light SolidDerivedAPI NullSequenceAPI DetectionAPI
open LiquidNullSequence CondensedDeep CondensedDeepExt CondensedDeepExt.Solid
namespace CondensedFrontier.Internal
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
attribute [local instance] HasDerivedCategory.standard

open CategoryTheory.Pretriangulated
local notation "U" => D₀ ProdZ
variable {p : ℕ}
open CategoryTheory.Abelian

abbrev target (hp : 2 ≤ p) := C (Adic p)
  (completion_solid (w := fixedBase p) (fun _ => hp))

lemma no_maps {X Y : A} (hx : IsLightSolid X) (hy : IsLightSolid Y)
    (n : ℤ) (h : ∀ m : ℕ, (m : ℤ) = n → Subsingleton (Ext.{0} X Y m)) :
    Subsingleton ((C X hx)⟦-n⟧ ⟶ C Y hy) := by
  have hs : Subsingleton ((singleFunctor A 0).obj X ⟶ ((singleFunctor A 0).obj Y)⟦n⟧) := by
    by_cases hn : n < 0
    · exact negative_disappears _ _ n hn
    lift n to ℕ using (by omega : 0 ≤ n)
    have := h n rfl
    exact (Ext.homEquiv (X := X) (Y := Y) (n := n)).symm.injective.subsingleton
  let e := (derivedLightSolidProperty ℤ).fullyFaithfulι.homEquiv
    (X := C X hx) (Y := (C Y hy)⟦n⟧)
  let t := e.trans ((Iso.refl _).homCongr ((embedSolid.commShiftIso n).app _))
  exact ⟨fun _ _ => (back n _ _).injective (t.injective (hs.elim _ _))⟩

lemma power_vanish (hp : 2 ≤ p) {X : A} (hx : IsLightSolid X)
    (hi : IsIso (p • 𝟙 X)) (n : ℤ) :
    Subsingleton ((D₀ X ⊗ U)⟦-n⟧ ⟶ target hp) := by
  let F := Solid.coeff (D₀ X) 0
  let B := F.obj ProdZ
  have hb : IsLightSolid B := (isDerivedLightSolid_iff_homology _).mp (D₀ X ⊗ U).property 0
  have hb' : IsIso (p • 𝟙 B) := by
    let L := rightDegree ProdZ
    exact functor_scalar L p hi
  let e : D₀ X ⊗ U ≅ C B hb :=
    Tensor.atHeart _ hb (fun _ hn => off_zero hx hn) (Iso.refl B) ≪≫ reflectIso _ hb
  have := no_maps hb (completion_solid (w := fixedBase p) (fun _ => hp)) n
    (fun m _ => complete_orthogonal hp hb' m)
  exact (((shiftFunctor DSolid (-n)).mapIso e).homCongr (Iso.refl (target hp))).injective.subsingleton

lemma vanish_test (hp : 2 ≤ p) {X : A} (hx : IsLightSolid X) (hi : IsIso (p • 𝟙 X))
    (n : ℤ) : Subsingleton (D₀ X ⊗ U⟦-n⟧ ⟶ target hp) := by
  let _ := (solidLeft (D₀ X)).shift
  have := power_vanish hp hx hi n
  let e := ((tensorLeft (D₀ X)).commShiftIso (-n)).app U
  exact ⟨fun _ _ => (e.homCongr (Iso.refl (target hp))).injective (this.elim _ _)⟩

end CondensedFrontier.Internal
