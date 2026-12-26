import CondensedFrontier.Residue

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.MonoidalCategory
open LiquidNullSequence DerivedCondensed.Light CondensedAnalytic.LiquidTheory
open CondensedDeep CondensedDeepExt
namespace CondensedFrontier
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
local notation "Fr" => LiquidNullSequence.Free

variable {p : ℕ}

def pointReduction (hp : 2 ≤ p) : (Adic p ⟶ Adic p) →+ Points (residue p) :=
  AddMonoidHom.mk' (fun f => adic_end hp f ≫ cokernel.π (mulAdic p)) (by
    intro x y
    rw [map_add,Preadditive.add_comp])

lemma reduction_onto (hp : 2 ≤ p) : Function.Surjective (pointReduction hp) := by
  intro a
  have := point_projective
  obtain ⟨v,hv⟩ := (adic_end hp).surjective (Projective.factorThru a (cokernel.π (mulAdic p)))
  refine ⟨v,?_⟩
  change adic_end hp v ≫ _ = _
  rw [hv,Projective.factorThru_comp]

lemma residue_kernel (hp : 2 ≤ p) (v : Adic p ⟶ Adic p) :
    delta (adic_mono hp) (Adic p) v = 0 ↔ pointReduction hp v = 0 := by
  rw [delta_zero]
  change _ ↔ adic_end hp v ≫ cokernel.π (mulAdic p) = 0
  constructor
  · rintro ⟨u,rfl⟩
    rw [mulAdic,Preadditive.nsmul_comp,Category.id_comp,map_nsmul,
      Preadditive.nsmul_comp,← Preadditive.comp_nsmul,mult_zero,comp_zero]
  · intro h
    have := adic_mono hp
    obtain ⟨u,hu⟩ := (adic_end hp).surjective (Abelian.monoLift _ _ h)
    refine ⟨u,(adic_end hp).injective ?_⟩
    rw [mulAdic,Preadditive.nsmul_comp,Category.id_comp,map_nsmul,hu]
    have he : Abelian.monoLift _ _ h ≫ mulAdic p = adic_end hp v := Abelian.monoLift_comp _ _ h
    have e (x : Points (Adic p)) : x ≫ mulAdic p = p • x := by
      rw [mulAdic,Preadditive.comp_nsmul,Category.comp_id]
    exact (e _).symm.trans he
def residue_ext (hp : 2 ≤ p) : Ext.{0} (residue p) (Adic p) 1 ≃+ ZMod p :=
  let e := sameCokernel _ _ (delta_onto (adic_mono hp) (adic_self_ext hp 0))
    (reduction_onto hp) (residue_kernel hp)
  let t : Points (residue p) ≃+ Points (disc (ZMod p)) :=
    { toFun := fun u => u ≫ (residueIso hp).hom
      invFun := fun u => u ≫ (residueIso hp).inv
      left_inv := fun _ => by dsimp only; rw [Category.assoc,Iso.hom_inv_id,Category.comp_id]
      right_inv := fun _ => by dsimp only; rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]
      map_add' := fun _ _ => Preadditive.add_comp _ _ _ _ _ _ }
  (e.trans t).trans (pointDiscrete _)

theorem residue_hom (hp : 2 ≤ p) : Subsingleton (residue p ⟶ Adic p) := by
  have := adic_mono hp
  apply quotient_hom
  intro g h
  apply (cancel_mono (mulAdic p)).mp
  rw [mulAdic,Preadditive.comp_nsmul,Category.comp_id,zero_comp]
  rwa [mulAdic,Preadditive.nsmul_comp,Category.id_comp] at h

theorem residue_high (hp : 2 ≤ p) (n : ℕ) :
    Subsingleton (Ext.{0} (residue p) (Adic p) (n+2)) :=
  quotient_high (adic_mono hp) n (adic_self_ext hp n) (adic_self_ext hp (n+1))

end CondensedFrontier
