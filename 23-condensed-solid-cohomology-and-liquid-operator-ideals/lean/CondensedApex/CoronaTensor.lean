import CondensedApex.GridSquare
import CondensedApex.GridCut
import CondensedApex.TensorExact
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier
namespace CondensedApex.Grid
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
open CondensedDeepExt.Solid hiding coord assemble assemble_coord
open CondensedFrontier.Tensor CondensedFrontier.Scale
attribute [local instance] HasDerivedCategory.standard
variable {p : ℕ}

theorem cq_clean (hp : Nat.Prime p) : Clean (D₀ (integral p)) (corona p) :=
  clean_third hp (square_off hp) (clean_exchange (bc_clean hp)) (inside hp)

theorem share (hp : Nat.Prime p) {T : A}
    (u : T ⟶ pairAt (integral p) (series p))
    (h : u ≫ actPair (inc p) (𝟙 _) ≫ actPair (𝟙 _) (proj p) = 0) :
    u ≫ actPair (𝟙 _) (proj p) = 0 := by
  have hb := row_exact hp (bc_clean hp) (col_mono hp)
  have := hb.mono_f
  obtain ⟨v,hv⟩ := hb.exact.lift' (u ≫ actPair (inc p) (𝟙 _)) (by
    exact (Category.assoc _ _ _).trans h)
  have hm : Mono (inc p) := integral_mono hp.two_le
  let x := (u ≫ actPair (inc p) (𝟙 _)) ≫ encode hp
  have hx : x ≫ cokernel.π (inc p) = 0 := by
    unfold x
    rw [Category.assoc (u ≫ _)]
    exact intersection hp u v hv.symm
  let w := Abelian.monoLift (inc p) x hx ≫ (square_zero hp).inv
  have he : w ≫ actPair (𝟙 _) (inc p) = u := by
    have := row_mono hp
    have := encode_iso hp
    apply (cancel_mono (actPair (inc p) (𝟙 (series p)))).mp
    apply (cancel_mono (encode hp)).mp
    rw [Category.assoc w,actPair_comp,Category.id_comp,Category.comp_id,
      Category.assoc w,square_inclusion]
    unfold w
    rw [Category.assoc,Iso.inv_hom_id_assoc,Abelian.monoLift_comp]
  rw [← he,Category.assoc]
  exact (congrArg (w ≫ ·) (rowSeq p (integral p)).zero).trans comp_zero

theorem desc_mono (hp : Nat.Prime p) :
    Mono (actPair (inc p) (𝟙 (corona p))) := by
  have hs := row_exact hp (square_off hp) (inside hp)
  let f := actPair (𝟙 (integral p)) (proj p)
  have : Epi f := hs.epi_g
  apply Preadditive.mono_of_cancel_zero
  intro T u hu
  apply (cancel_epi (pullback.fst u f)).mp
  rw [pullback.condition,comp_zero]
  apply share hp
  rw [← Category.assoc,Category.assoc,actPair_comp,Category.comp_id,Category.id_comp]
  have e : f ≫ actPair (inc p) (𝟙 (corona p)) = actPair (inc p) (proj p) := by
    unfold f
    rw [actPair_comp,Category.id_comp,Category.comp_id]
  rw [← e,← Category.assoc,← pullback.condition,Category.assoc,hu,comp_zero]

theorem outer_mono (hp : Nat.Prime p) :
    Mono (actPair (𝟙 (corona p)) (inc p)) := by
  have := desc_mono hp
  rw [act_left] at this
  rw [act_right]
  let e := exchange (corona p)
  have h : Mono ((bilinear.flip.obj (corona p)).map (inc p) ≫ e.hom.app _) := by
    infer_instance
  rw [e.hom.naturality] at h
  have t := mono_comp (e.inv.app (integral p)) (e.hom.app (integral p) ≫
    (Solid.coeff (D₀ (corona p)) 0).map (inc p))
  rw [e.inv_hom_id_app_assoc] at t
  exact t

theorem qq_clean (hp : Nat.Prime p) : Clean (D₀ (corona p)) (corona p) :=
  clean_third hp (clean_exchange (cq_clean hp)) (clean_exchange (bq_clean hp)) (outer_mono hp)

def productMixed (hp : Nat.Prime p) :
    D₀ (integral p) ⊗ D₀ (series p) ≅ D₀ (pairAt (integral p) (series p)) :=
  at_zero (clean_exchange (bc_clean hp))

def productBCorona (hp : Nat.Prime p) :
    D₀ (series p) ⊗ D₀ (corona p) ≅
      D₀ (cokernel (actPair (𝟙 (series p)) (inc p))) :=
  at_zero (bq_clean hp) ≪≫ fromHeart.mapIso (quotientModel hp (bc_clean hp) (col_mono hp))

def productCCorona (hp : Nat.Prime p) :
    D₀ (integral p) ⊗ D₀ (corona p) ≅
      D₀ (cokernel (actPair (𝟙 (integral p)) (inc p))) :=
  at_zero (cq_clean hp) ≪≫ fromHeart.mapIso (quotientModel hp (square_off hp) (inside hp))

def productCorona (hp : Nat.Prime p) :
    D₀ (corona p) ⊗ D₀ (corona p) ≅
      D₀ (cokernel (actPair (𝟙 (corona p)) (inc p))) :=
  at_zero (qq_clean hp) ≪≫ fromHeart.mapIso
    (quotientModel hp (clean_exchange (cq_clean hp)) (outer_mono hp))

end CondensedApex.Grid
