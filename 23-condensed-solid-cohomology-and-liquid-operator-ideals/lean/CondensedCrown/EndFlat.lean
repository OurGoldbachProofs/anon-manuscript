import CondensedCrown.EndValuation
import CondensedCrown.EndCompact
import CondensedFrontier.FlatAdic
import Mathlib.CategoryTheory.Abelian.Refinements

/-! Multiplication by a nonzero integer is injective on the quotient object. -/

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


variable [Fact p.Prime]

lemma cancel_residual {T : LightProfinite.{0}} (v : LiquidNullSequence.Free T ⟶ Adic p)
    (t : T) (n : ℕ) (h : residues (w := fixedBase p) (p • v) (1+n) t = 0) :
    residues (w := fixedBase p) v n t = 0 := by
  let a : Point ⟶ T := CompHausLike.ofHom _ ⟨fun _ => t,continuous_const⟩
  obtain ⟨f,hf⟩ := testOne_onto (Fact.out : p.Prime).two_le (freeProfinite.map a ≫ v)
  let x := End.of f
  have he : pointOne p ≫ x.asHom = freeProfinite.map a ≫ v := by rw [← at_one]; exact hf
  have hz : digit p (1+n) ((p : Scalar p)^1 * x) = 0 := by
    rw [pow_one,← nsmul_eq_mul,digit_spec]
    change residues (w := fixedBase p) (pointOne p ≫ (p • x.asHom)) _ _ = 0
    rw [Preadditive.comp_nsmul,he,← Preadditive.comp_nsmul,residues_natural]
    exact h
  have hr := (digit_scale 1 n x).mp hz
  rw [digit_spec,he,residues_natural] at hr
  exact hr

lemma saturated {X : A} (u : X ⟶ series p) (h : p • (u ≫ ontoQ p) = 0) :
    u ≫ ontoQ p = 0 := by
  have hp := (Fact.out : p.Prime).two_le
  apply hom_ext_freeSections
  intro T v
  have he : (p • (v ≫ u)) ≫ ontoQ p = 0 := by
    rw [Preadditive.nsmul_comp,Category.assoc,← Preadditive.comp_nsmul,h,comp_zero]
  rw [comp_zero,← Category.assoc,zero_on_family hp]
  intro n
  obtain ⟨N,hN⟩ := ((zero_on_family hp _).mp he) (1+n)
  refine ⟨N,fun i hi t => cancel_residual _ t n ?_⟩
  have e := hN i hi t
  simp only [Preadditive.nsmul_comp] at e
  exact e

lemma prime_mono (p : ℕ) [Fact p.Prime] : Mono (p • 𝟙 (corona p)) := by
  apply Preadditive.mono_of_cancel_zero
  intro X f hf
  rw [Preadditive.comp_nsmul,Category.comp_id] at hf
  obtain ⟨Y,b,_,u,hb⟩ := surjective_up_to_refinements_of_epi (ontoQ p) f
  apply (cancel_epi b).mp
  rw [hb,comp_zero]
  exact saturated u (by rw [← hb,← Preadditive.comp_nsmul,hf,comp_zero])

lemma quotient_mono {m : ℕ} (h : m ≠ 0) : Mono (m • 𝟙 (corona p)) := by
  have hp := (Fact.out : p.Prime)
  induction m using Nat.recOnMul with
  | zero => exact False.elim (h rfl)
  | one => rw [one_smul]; infer_instance
  | prime q hq =>
    by_cases e : q = p
    · subst q; exact prime_mono p
    have := scalar_unit hp.two_le ((Nat.coprime_primes hq hp).mpr e)
    infer_instance
  | mul a b ha hb =>
    have := ha (left_ne_zero_of_mul h)
    have := hb (right_ne_zero_of_mul h)
    rw [show (a*b) • 𝟙 (corona p) = (a • 𝟙 _) ≫ (b • 𝟙 _) by
      rw [Preadditive.nsmul_comp,Category.id_comp,mul_smul]]
    infer_instance

theorem quotient_flat (p : ℕ) [Fact p.Prime] : PreservesFiniteLimits (tensorLeft (corona p)) := by
  apply CondensedFrontier.Tensor.flat_scale
  intro z hz
  have := quotient_mono (p := p) (Int.natAbs_ne_zero.mpr hz)
  apply Preadditive.mono_of_cancel_zero
  intro X f h
  rw [Preadditive.comp_zsmul,Category.comp_id] at h
  apply (cancel_mono (z.natAbs • 𝟙 (corona p))).mp
  rw [Preadditive.comp_nsmul,Category.comp_id,zero_comp]
  exact natAbs_nsmul_eq_zero.mpr h

end CondensedCrown.Corona
