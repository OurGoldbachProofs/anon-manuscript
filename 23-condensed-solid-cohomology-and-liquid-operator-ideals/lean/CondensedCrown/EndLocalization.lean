import CondensedCrown.EndBaseChange
import CondensedCrown.EndInvert

/-! Identification of the solid tensor's degree zero endomorphisms. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier
open CondensedDeepExt.Solid hiding coord assemble assemble_coord
open CondensedFrontier.Tensor
open CondensedApex.Corona CondensedZenith.Endomorphism
namespace CondensedCrown.Corona
local notation "A" => LightCondAb
attribute [local instance] HasDerivedCategory.standard
variable {p : ℕ}

def towerMap (hp : 2 ≤ p) :
    tower p ⟶ Crt.localDiagram p (fixedBase p) ⋙ tensorZero p :=
  NatTrans.ofSequence (fun _ => (baseFiber hp).inv) (by
    intro i
    have hl : (Crt.localDiagram p (fixedBase p)).map (homOfLE (Nat.le_succ i)) =
        p • 𝟙 (Adic p) := Functor.ofSequence_map_homOfLE_succ _ _
    erw [tower_next,Functor.comp_map,hl,Functor.map_nsmul,CategoryTheory.Functor.map_id,
      Preadditive.nsmul_comp,Category.id_comp,Preadditive.comp_nsmul,Category.comp_id])

def towerIso (hp : 2 ≤ p) :
    tower p ≅ Crt.localDiagram p (fixedBase p) ⋙ tensorZero p := by
  have h (i : ℕ) : IsIso ((towerMap hp).app i) :=
    (show IsIso (baseFiber hp).inv from inferInstance)
  have := NatIso.isIso_of_isIso_app (towerMap hp)
  exact asIso (towerMap hp)

theorem fraction_end [Fact p.Prime] :
    ∃ e : End (corona p) →+* End (fractionObject p),
      Function.Injective e ∧ IsUnit (p : End (fractionObject p)) ∧
      ∀ x, ∃ n : ℕ, ∃ a, e a = p^n • x := by
  have hp := (Fact.out : p.Prime).two_le
  have := quotient_flat p
  have := coeff_preserves (J := ℕ) (corona p)
  let hc := isColimitOfPreserves (tensorZero p) (Crt.localIsColimit hp)
  let hd := (IsColimit.precomposeHomEquiv (towerIso hp) _).symm hc
  exact fractions hd (functor_scalar (tensorZero p) _ (local_mul_iso hp))

def heartEnd {X : A} (h : IsLightSolid X) : End X ≃+* End (D₀ X) where
  toFun := (fromHeart.mapEnd X)
  invFun u := End.of ((arrows h).symm u.asHom)
  left_inv x := by
    apply End.ext
    change (arrows h).symm (fromHeart.map x.asHom) = _
    rw [← arrows_apply h,Equiv.symm_apply_apply]
  right_inv x := by
    apply End.ext
    change fromHeart.map ((arrows h).symm x.asHom) = _
    rw [← arrows_apply h,Equiv.apply_symm_apply]
  map_mul' := map_mul _
  map_add' f g := End.ext (fromHeart.map_add (f := f.asHom) (g := g.asHom))

def tensorEnd (p : ℕ) [Fact p.Prime] : End (fractionObject p) ≃+* End (fieldTensor p) :=
  let u := (fieldHeart p).symm
  (heartEnd (fraction_solid p)).trans {
    u.conj with
    map_add' := fun f g => by
      apply End.ext
      change u.inv ≫ (f.asHom + g.asHom) ≫ u.hom =
        (u.inv ≫ f.asHom ≫ u.hom) + (u.inv ≫ g.asHom ≫ u.hom)
      rw [Preadditive.add_comp,Preadditive.comp_add] }

theorem localized_end [Fact p.Prime] :
    ∃ e : End (corona p) →+* End (fieldTensor p),
      Function.Injective e ∧ IsUnit (p : End (fieldTensor p)) ∧
      ∀ x, ∃ n : ℕ, ∃ a, e a = p^n • x := by
  obtain ⟨e,he,hu,hf⟩ := fraction_end (p := p)
  let g := tensorEnd p
  refine ⟨g.toRingHom.comp e,g.injective.comp he,?_,fun x => ?_⟩
  · rw [← map_natCast g p]
    exact hu.map g
  obtain ⟨n,a,h⟩ := hf (g.symm x)
  refine ⟨n,a,?_⟩
  change g (e a) = _
  rw [h,nsmul_eq_mul,nsmul_eq_mul,map_mul,map_natCast,RingEquiv.apply_symm_apply]

end CondensedCrown.Corona
