import CondensedCrown.EndTower
import CondensedCrown.EndFlat

/-! Clearing denominators in a filtered union of copies of the quotient. -/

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


variable {c : Cocone (tower p)}

lemma scale_power_injective {X Y : A} (hi : IsIso (p • 𝟙 Y)) (i : ℕ) :
    Function.Injective (fun f : X ⟶ Y => p^i • f) := by
  induction i with
  | zero => simp; exact Function.injective_id
  | succ i ih =>
    intro f g h
    apply ih
    apply (hom_scale_of_iso X hi).injective
    simpa only [pow_succ',mul_smul] using h

lemma first_leg_ext (hc : IsColimit c) (hi : IsIso (p • 𝟙 c.pt)) {f g : c.pt ⟶ c.pt}
    (h : leg c 0 ≫ f = leg c 0 ≫ g) : f = g := by
  apply hc.hom_ext
  intro i
  change leg c i ≫ f = leg c i ≫ g
  apply scale_power_injective hi i
  dsimp only
  rw [← Preadditive.nsmul_comp,← Preadditive.nsmul_comp,tower_clear,h]

theorem clear_denominator [Fact p.Prime] (hc : IsColimit c) (hi : IsIso (p • 𝟙 c.pt))
    (x : End c.pt) : ∃ n : ℕ, ∃ a, extendRing c hc a = p^n • x := by
  obtain ⟨n,f,hf⟩ := bounded_stage hc (leg_mono c hc (prime_mono p)) (leg c 0 ≫ x.asHom)
  change corona p ⟶ corona p at f
  change f ≫ leg c n = _ at hf
  refine ⟨n,End.of f,End.ext ?_⟩
  apply first_leg_ext hc hi
  change leg c 0 ≫ (extend c hc (End.of f)).asHom = leg c 0 ≫ (p^n • x.asHom)
  rw [extend_leg,Preadditive.comp_nsmul,← hf,← Preadditive.comp_nsmul,tower_clear]

/-- The degree-zero endomorphism ring is obtained by adjoining the inverse of p. -/
theorem fractions [Fact p.Prime] (hc : IsColimit c) (hi : IsIso (p • 𝟙 c.pt)) :
    ∃ e : End (corona p) →+* End c.pt, Function.Injective e ∧ IsUnit (p : End c.pt) ∧
      ∀ x, ∃ n : ℕ, ∃ a, e a = p^n • x := by
  refine ⟨extendRing c hc,extend_injective c hc (prime_mono p),?_,clear_denominator hc hi⟩
  rw [← mul_one (p : End c.pt),← nsmul_eq_mul,isUnit_iff_isIso]
  exact hi

end CondensedCrown.Corona
