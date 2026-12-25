import CondensedDeepExt.HomTelescope
import Mathlib.Algebra.Homology.ShortComplex.Pushout

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open MonoidalCategory LiquidNullSequence DerivedCondensed.Light
open CondensedAnalytic.LiquidTheory CondensedDeep
namespace CondensedDeepExt

attribute [local instance] discrete_additive

def modInteger : ℚ →+ RatModInt := QuotientAddGroup.mk' _

lemma modInteger_exact : Function.Exact (Int.castAddHom ℚ) modInteger := by
  intro q
  change (↑q : RatModInt) = 0 ↔ ∃ n : ℤ, (n : ℚ) = q
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  simp only [zsmul_eq_mul, mul_one]

lemma modInteger_onto : Function.Surjective modInteger :=
  QuotientAddGroup.mk'_surjective _

lemma summand_zero_rational : summand 0 ≫ rationalSequence.g = discreteArrow (Int.castAddHom ℚ) := by
  change discreteFunctor.map (basisArrow 0) ≫ discreteFunctor.map _ = discreteFunctor.map _
  rw [← discreteFunctor.map_comp]
  congr 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change fraction factorialBase (Finsupp.single 0 x) = (x : ℚ)
  rw [fraction_single, place, Nat.cast_one, div_one]

abbrev ratModSequence := ShortComplex.mk (summand 0 ≫ rationalSequence.g)
  (discreteArrow modInteger) (by rw [summand_zero_rational]; exact disc_zero modInteger_exact)

theorem ratMod_exact : ratModSequence.ShortExact := by
  let S := ShortComplex.mk (discreteArrow (Int.castAddHom ℚ))
    (discreteArrow modInteger) (disc_zero modInteger_exact)
  have e : ratModSequence ≅ S := ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by
      rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
      exact summand_zero_rational.symm) (by rw [Iso.refl_hom, Iso.refl_hom,
        Category.id_comp, Category.comp_id])
  exact (ShortComplex.shortExact_iff_of_iso e).mpr
    (disc_sequence Int.cast_injective modInteger_exact modInteger_onto)

def adeleUnit : 𝟙_ LightCondAb ⟶ disc ℚ :=
  unitDiscrete.hom ≫ discreteArrow (Int.castAddHom ℚ)

lemma adeleUnit_mod : adeleUnit ≫ discreteArrow modInteger = 0 := by
  rw [adeleUnit, Category.assoc, disc_zero modInteger_exact, comp_zero]

abbrev adeleBase := ShortComplex.mk adeleUnit (discreteArrow modInteger) adeleUnit_mod

theorem adele_base_exact : adeleBase.ShortExact := by
  have e : adeleBase ≅ ratModSequence :=
    ShortComplex.isoMk unitDiscrete (Iso.refl _) (Iso.refl _) (by
      change unitDiscrete.hom ≫ summand 0 ≫ rationalSequence.g = adeleUnit ≫ 𝟙 _
      rw [summand_zero_rational, Category.comp_id]
      rfl) (by simp [ratModSequence, adeleBase])
  exact (ShortComplex.shortExact_iff_of_iso e).mpr ratMod_exact

/-- The amalgamated sum of the profinite integers and the discrete rationals
over their common copy of the integers, in light condensed abelian groups. -/
abbrev FiniteAdeles := pushout (diagonal factorialBase) adeleUnit

def adeleFromH : ProfiniteIntegers ⟶ FiniteAdeles := pushout.inl _ _
def adeleFromQ : disc ℚ ⟶ FiniteAdeles := pushout.inr _ _

lemma adele_square : diagonal factorialBase ≫ adeleFromH = adeleUnit ≫ adeleFromQ :=
  pushout.condition

def adeleToS : FiniteAdeles ⟶ AdelicQuotient :=
  pushout.desc (modDiagonal factorialBase) 0 (by rw [diagonal_zero, comp_zero])

def adeleToD : FiniteAdeles ⟶ disc RatModInt :=
  pushout.desc 0 (discreteArrow modInteger) (by rw [adeleUnit_mod, comp_zero])

lemma adele_hs : adeleFromH ≫ adeleToS = modDiagonal factorialBase :=
  pushout.inl_desc _ _ _

lemma adele_qs : adeleFromQ ≫ adeleToS = 0 := pushout.inr_desc _ _ _

lemma adele_hd : adeleFromH ≫ adeleToD = 0 := pushout.inl_desc _ _ _

lemma adele_qd : adeleFromQ ≫ adeleToD = discreteArrow modInteger :=
  pushout.inr_desc _ _ _

abbrev adeleSequenceQ := ShortComplex.mk adeleFromQ adeleToS adele_qs
abbrev adeleSequenceH := ShortComplex.mk adeleFromH adeleToD adele_hd

theorem adele_exact_q : adeleSequenceQ.ShortExact :=
  (diagonal_sequence factorial_lower).push adeleUnit

theorem adele_exact_h : adeleSequenceH.ShortExact := by
  have hm : Mono adeleUnit := adele_base_exact.mono_f
  have he := disc_epi modInteger_onto
  have hE : Epi adeleToD := epi_of_epi_fac adele_qd
  refine { mono_f := inferInstanceAs (Mono (pushout.inl (diagonal factorialBase) adeleUnit))
           epi_g := hE
           exact := ShortComplex.exact_of_g_is_cokernel _ ?_ }
  apply CokernelCofork.IsColimit.ofπ' adeleToD adele_hd
  intro X f hf
  have hk : adeleUnit ≫ adeleFromQ ≫ f = 0 := by
    rw [← Category.assoc, ← adele_square, Category.assoc, hf, comp_zero]
  let g := adele_base_exact.exact.desc (adeleFromQ ≫ f) hk
  have hg : discreteArrow modInteger ≫ g = adeleFromQ ≫ f :=
    adele_base_exact.exact.g_desc _ hk
  refine ⟨g, ?_⟩
  apply pushout.hom_ext
  · change adeleFromH ≫ adeleToD ≫ g = _
    rw [← Category.assoc, adele_hd, zero_comp]
    exact hf.symm
  · change adeleFromQ ≫ adeleToD ≫ g = _
    rw [← Category.assoc, adele_qd, hg]
    rfl

end CondensedDeepExt
