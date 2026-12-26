import CondensedFrontier.Silence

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
variable {X Y V W : DSolid}

lemma first_test (T : Triangle DSolid) (h : T ∈ distTriang DSolid)
    (hz : Subsingleton (T.obj₃ ⟶ W)) (hz' : Subsingleton (T.obj₃⟦(-1:ℤ)⟧ ⟶ W)) :
    Function.Bijective (fun u : T.obj₂ ⟶ W => T.mor₁ ≫ u) := by
  constructor
  · intro u v he
    apply sub_eq_zero.mp
    obtain ⟨a,ha⟩ := Triangle.yoneda_exact₂ _ h (u-v)
      (by rw [Preadditive.comp_sub,sub_eq_zero]; exact he)
    rw [ha,hz.elim a 0,comp_zero]
  · intro u
    obtain ⟨a,ha⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ h) u (hz'.elim _ _)
    exact ⟨a,ha.symm⟩

def premap (f : X ⟶ Y) (V : DSolid) : (ihom Y).obj V ⟶ (ihom X).obj V :=
  (solidAdjunction X).homEquiv _ _ ((f ▷ _) ≫ (solidAdjunction Y).counit.app V)

lemma premap_spec (f : X ⟶ Y) (u : Y ⊗ W ⟶ V) :
    (solidAdjunction X).homEquiv W V ((f ▷ W) ≫ u) =
      (solidAdjunction Y).homEquiv W V u ≫ premap f V := by
  apply ((solidAdjunction X).homEquiv W V).symm.injective
  rw [Equiv.symm_apply_apply,Adjunction.homEquiv_naturality_left_symm,
    premap,Equiv.symm_apply_apply]
  let g := (solidAdjunction Y).homEquiv W V u
  have he : (Y ◁ g) ≫ (solidAdjunction Y).counit.app V = u :=
    ((solidAdjunction Y).homEquiv_counit W V g).symm.trans
      (Equiv.symm_apply_apply _ _)
  change _ = (X ◁ g) ≫ (f ▷ _) ≫ _
  rw [← Category.assoc,whisker_exchange,Category.assoc,he]

lemma premap_test (f : X ⟶ Y) (V : DSolid)
    (h : ∀ n : ℤ, Function.Bijective (fun u : Y ⊗ U⟦-n⟧ ⟶ V => (f ▷ _) ≫ u)) :
    IsIso (premap f V) := by
  apply iso_test
  intro n
  exact bij_square _ _ ((solidAdjunction Y).homEquiv _ _)
    ((solidAdjunction X).homEquiv _ _) (premap_spec f) (h n)

def restrict (hp : 2 ≤ p) {S : ShortComplex A} (h : S.ShortExact)
    (hx : IsLightSolid S.X₃) (hi : IsIso (p • 𝟙 S.X₃)) :
    (ihom (D₀ S.X₂)).obj (target hp) ≅ (ihom (D₀ S.X₁)).obj (target hp) := by
  have he : IsIso (premap (fromHeart.map S.f) (target hp)) := by
    apply premap_test
    intro n
    let _ := (solidRight (U⟦-n⟧)).shift
    have := (solidRight (U⟦-n⟧)).triangulated
    let F := Lsolid ⋙ tensorRight (U⟦-n⟧)
    apply first_test _ (F.map_distinguished _ h.singleTriangle_distinguished) (vanish_test hp hx hi n)
    let _ := (solidLeft (D₀ S.X₃)).shift
    let e : (D₀ S.X₃ ⊗ U⟦-n⟧)⟦(-1:ℤ)⟧ ≅ (D₀ S.X₃ ⊗ U)⟦-(n+1)⟧ :=
      (shiftFunctor DSolid (-1:ℤ)).mapIso (((tensorLeft (D₀ S.X₃)).commShiftIso (-n)).app U) ≪≫
        ((shiftFunctorAdd' DSolid (-n) (-1) (-(n+1)) (by omega)).app _).symm
    exact ⟨fun _ _ => (e.homCongr (Iso.refl (target hp))).injective
      ((power_vanish hp hx hi (n+1)).elim _ _)⟩
  exact asIso (premap (fromHeart.map S.f) (target hp))

end CondensedFrontier.Internal
