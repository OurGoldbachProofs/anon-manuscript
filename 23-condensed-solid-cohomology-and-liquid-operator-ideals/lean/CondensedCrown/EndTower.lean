import CondensedCrown.EndCover

/-! Endomorphisms along the repeated multiplication diagram. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCondensed.Light LiquidNullSequence CondensedAnalytic.LiquidTheory
open CondensedDeep CondensedDeepExt CondensedFrontier
open CondensedApex.Corona CondensedZenith.Endomorphism
namespace CondensedCrown.Corona
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
attribute [local instance] copies_limits copies_colimits power_add onto_epi
variable {p : ℕ}


abbrev tower (p : ℕ) : ℕ ⥤ A :=
  Functor.ofSequence (X := fun _ => corona p) (fun _ => p • 𝟙 _)

lemma tower_next (p i : ℕ) :
    (tower p).map (homOfLE (Nat.le_succ i)) = p • 𝟙 (corona p) :=
  Functor.ofSequence_map_homOfLE_succ _ i

lemma tower_monic (hp : Mono (p • 𝟙 (corona p))) (i j : ℕ) (f : i ⟶ j) :
    Mono ((tower p).map f) := by
  have h (i j : ℕ) (he : i ≤ j) : Mono ((tower p).map (homOfLE he)) := by
    induction j, he using Nat.le_induction with
    | base =>
      rw [show homOfLE (le_refl i) = 𝟙 i from rfl,CategoryTheory.Functor.map_id]
      infer_instance
    | succ j hj ih =>
      have e : homOfLE (Nat.le.step hj) = homOfLE hj ≫ homOfLE (Nat.le_succ j) :=
        Subsingleton.elim _ _
      erw [e,Functor.map_comp,tower_next]
      change Mono (_ ≫ (p • 𝟙 (corona p)))
      exact @mono_comp _ _ _ _ _ _ ih _ hp
  rw [show f = homOfLE (leOfHom f) from Subsingleton.elim _ _]
  exact h i j _

variable (c : Cocone (tower p)) (hc : IsColimit c)

abbrev leg (i : ℕ) : corona p ⟶ c.pt := c.ι.app i

lemma tower_step (i : ℕ) : p • leg c (i+1) = leg c i := by
  have h := c.w (homOfLE (Nat.le_succ i))
  erw [tower_next,Preadditive.nsmul_comp,Category.id_comp] at h
  exact h

lemma tower_clear (i : ℕ) : p^i • leg c i = leg c 0 := by
  induction i with
  | zero => rw [pow_zero,one_smul]
  | succ i ih => rw [pow_succ,mul_smul,tower_step,ih]

include hc in
lemma leg_mono (hp : Mono (p • 𝟙 (corona p))) (i : ℕ) : Mono (leg c i) := by
  have := tower_monic hp
  exact hc.mono_ι_app_of_isFiltered i

def twist (f : End (corona p)) : Cocone (tower p) where
  pt := c.pt
  ι := NatTrans.ofSequence (fun i => f.asHom ≫ leg c i) (by
    intro i
    erw [tower_next,Preadditive.nsmul_comp,Category.id_comp,← Preadditive.comp_nsmul,
      tower_step,Functor.const_obj_map,Category.comp_id]
    rfl)

def extend (f : End (corona p)) : End c.pt := End.of (hc.desc (twist c f))

lemma extend_leg (f : End (corona p)) (i : ℕ) :
    leg c i ≫ (extend c hc f).asHom = f.asHom ≫ leg c i :=
  hc.fac (twist c f) i

def extendRing : End (corona p) →+* End c.pt where
  toFun := extend c hc
  map_one' := by
    apply End.ext
    apply hc.hom_ext
    intro i
    change leg c i ≫ (extend c hc 1).asHom = leg c i ≫ 𝟙 _
    rw [extend_leg,Category.comp_id]
    exact Category.id_comp _
  map_mul' f g := by
    apply End.ext
    apply hc.hom_ext
    intro i
    change leg c i ≫ (extend c hc (f*g)).asHom =
      leg c i ≫ (extend c hc g).asHom ≫ (extend c hc f).asHom
    rw [extend_leg,← Category.assoc,extend_leg,Category.assoc,extend_leg]
    exact Category.assoc _ _ _
  map_zero' := by
    apply End.ext
    apply hc.hom_ext
    intro i
    change leg c i ≫ (extend c hc 0).asHom = leg c i ≫ 0
    rw [extend_leg,comp_zero]
    exact zero_comp
  map_add' f g := by
    apply End.ext
    apply hc.hom_ext
    intro i
    change leg c i ≫ (extend c hc (f+g)).asHom =
      leg c i ≫ ((extend c hc f).asHom + (extend c hc g).asHom)
    rw [extend_leg,Preadditive.comp_add,extend_leg,extend_leg]
    exact Preadditive.add_comp _ _ _ _ _ _

lemma extend_injective (hp : Mono (p • 𝟙 (corona p))) : Function.Injective (extendRing c hc) := by
  intro f g h
  have := leg_mono c hc hp 0
  apply End.ext
  apply (cancel_mono (leg c 0)).mp
  rw [← extend_leg c hc,← extend_leg c hc]
  exact congrArg (fun z : End c.pt => leg c 0 ≫ z.asHom) h

end CondensedCrown.Corona
