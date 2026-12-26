import CondensedApex.TransposedSequence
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
open CategoryTheory.Pretriangulated
variable {M : DSolid} (T : Triangle DSolid) (ht : T ∈ distTriang DSolid)
    (e : T.obj₁ ≅ (ihom T.obj₂).obj M) (b : T.obj₂ ≅ (ihom T.obj₁).obj M)
    (hb : e.hom ≫ premap T.mor₁ M = T.mor₁ ≫ b.hom)

include hb in
lemma test_pre (h : Tested T.mor₁) : Tested (premap T.mor₁ M) := by
  intro n u v huv
  apply (cancel_mono e.inv).mp
  apply h n
  apply (cancel_mono b.hom).mp
  change ((u ≫ e.inv) ≫ _) ≫ _ = ((v ≫ e.inv) ≫ _) ≫ _
  simp only [Category.assoc,← hb,Iso.inv_hom_id_assoc]
  exact huv

include ht hb in
lemma compare_cone (h : Tested T.mor₁)
    (sur : ∀ n : ℤ, Function.Surjective (fun u : U⟦-n⟧ ⟶ T.obj₂ => u ≫ T.mor₂)) :
    Nonempty (T.obj₃ ≅ ((ihom T.obj₃).obj M)⟦(1:ℤ)⟧) := by
  let d : (ihom T.obj₁).obj M ⟶ (ihom (T.obj₃⟦(-1:ℤ)⟧)).obj M := premap T.invRotate.mor₁ M
  have hd : T.mor₁ ≫ b.hom ≫ d = 0 := by
    unfold d
    erw [← Category.assoc,← hb,Category.assoc,delta_relation T ht,comp_zero]
  obtain ⟨g,hg⟩ := Triangle.yoneda_exact₂ T ht _ hd
  have hi : IsIso g := by
    apply iso_test
    intro n
    constructor
    · intro x y hxy
      apply sub_eq_zero.mp
      obtain ⟨u,hu⟩ := sur n (x-y)
      change u ≫ T.mor₂ = x-y at hu
      have hz : (u ≫ b.hom) ≫ d = 0 := by
        rw [Category.assoc,hg,← Category.assoc,hu,Preadditive.sub_comp,sub_eq_zero]
        exact hxy
      obtain ⟨v,hv⟩ := delta_kernel T ht _ hz
      have he : u = v ≫ e.inv ≫ T.mor₁ := by
        apply (cancel_mono b.hom).mp
        rw [hv,Category.assoc,Category.assoc,← hb,e.inv_hom_id_assoc]
      rw [← hu,he,Category.assoc,Category.assoc,comp_distTriang_mor_zero₁₂ T ht,
        comp_zero,comp_zero]
    · intro x
      obtain ⟨u,hu⟩ := onto T ht (test_pre T e b hb h) n x
      refine ⟨(u ≫ b.inv) ≫ T.mor₂,?_⟩
      change (_ ≫ _) ≫ g = x
      rw [Category.assoc,← hg,Category.assoc,b.inv_hom_id_assoc]
      exact hu
  exact ⟨asIso g ≪≫ inputShift _ _⟩

end CondensedApex.Corona
