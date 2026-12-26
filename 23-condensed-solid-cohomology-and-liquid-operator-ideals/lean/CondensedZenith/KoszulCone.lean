import CondensedApex.SelfCone
import CondensedApex.QuotientTest

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier CondensedApex.Corona
open CondensedDeepExt.Solid CondensedFrontier.Internal DetectionAPI
open CategoryTheory.Pretriangulated
namespace CondensedZenith.Koszul
local notation "A" => LightCondAb
local notation "U" => D₀ ProdZ
attribute [local instance] HasDerivedCategory.standard
variable {p : ℕ} {X Y : A}

lemma pre_scalar (M N : DSolid) (p : ℕ) :
    premap (p • 𝟙 M) N = p • 𝟙 ((ihom M).obj N) := by
  apply ((solidAdjunction M).homEquiv _ _).symm.injective
  erw [premap,Equiv.symm_apply_apply,Adjunction.homEquiv_counit]
  change (tensorRight ((ihom M).obj N)).map _ ≫ _ = (tensorLeft M).map _ ≫ _
  rw [Functor.map_nsmul,Functor.map_nsmul,CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id]
  rfl

variable {q : X ⟶ Y} {w : (p • 𝟙 X) ≫ q = 0}
variable (s : (ShortComplex.mk (p • 𝟙 X) q w).ShortExact)

abbrev scalarTriangle (s : (ShortComplex.mk (p • 𝟙 X) q w).ShortExact) :=
  Lsolid.mapTriangle.obj s.singleTriangle

lemma scalar_distinguished : scalarTriangle s ∈ distTriang DSolid :=
  Lsolid.map_distinguished _ s.singleTriangle_distinguished

lemma scalar_test (hx : IsLightSolid X) (hy : IsLightSolid Y) :
    Tested (scalarTriangle s).mor₁ ∧
      ∀ n : ℤ, Function.Surjective
        (fun u : U⟦-n⟧ ⟶ (scalarTriangle s).obj₂ => u ≫ (scalarTriangle s).mor₂) := by
  let T := scalarTriangle s
  have ht := scalar_distinguished s
  constructor
  · intro n f g h
    by_cases hn : n = 0
    · apply sub_eq_zero.mp
      have hv : Subsingleton (U⟦-n⟧ ⟶ T.invRotate.obj₁) := shift_off hy n (-1) (by omega)
      obtain ⟨a,ha⟩ := Triangle.coyoneda_exact₂ T.invRotate (inv_rot_of_distTriang _ ht)
        (f-g) (by erw [Preadditive.sub_comp,sub_eq_zero]; exact h)
      exact ha.trans ((congrArg (· ≫ T.invRotate.mor₁) (hv.elim a 0)).trans zero_comp)
    exact (off hx n hn).elim f g
  intro n f
  by_cases hn : n = 0
  · have hv : Subsingleton (U⟦-n⟧ ⟶ T.obj₁⟦(1:ℤ)⟧) := shift_off hx n 1 (by omega)
    obtain ⟨a,ha⟩ := Triangle.coyoneda_exact₃ T ht f (hv.elim _ _)
    exact ⟨a,ha.symm⟩
  exact ⟨0,(off hy n hn).elim _ _⟩

lemma scalar_compatibility {N : DSolid} (e : D₀ X ≅ (ihom (D₀ X)).obj N) :
    e.hom ≫ premap (scalarTriangle s).mor₁ N = (scalarTriangle s).mor₁ ≫ e.hom := by
  change e.hom ≫ premap (fromHeart.map (p • 𝟙 X)) N =
    fromHeart.map (p • 𝟙 X) ≫ e.hom
  rw [Functor.map_nsmul,CategoryTheory.Functor.map_id,pre_scalar,Preadditive.comp_nsmul,
    Preadditive.nsmul_comp,Category.comp_id,Category.id_comp]

/-- For a self-dual heart object, a scalar monomorphism gives duality in degree one. -/
def scalar_duality {N : DSolid} (hx : IsLightSolid X) (hy : IsLightSolid Y)
    (e : (ihom (D₀ X)).obj N ≅ D₀ X) :
    (ihom (D₀ Y)).obj N ≅ (D₀ Y)⟦(-1:ℤ)⟧ :=
  let h := scalar_test s hx hy
  let i := (compare_cone (M := N) (scalarTriangle s) (scalar_distinguished s)
    e.symm e.symm (scalar_compatibility s e.symm) h.1 h.2).some
  ((shiftFunctorCompIsoId DSolid (1:ℤ) (-1) (by decide)).app _).symm ≪≫
    (shiftFunctor DSolid (-1:ℤ)).mapIso i.symm

end CondensedZenith.Koszul
