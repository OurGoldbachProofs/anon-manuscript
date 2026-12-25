import CondensedDeepExt.CrtAdele
import CondensedDeepExt.HomRationalTarget

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open MonoidalCategory LiquidNullSequence DerivedCondensed.Light
open CondensedAnalytic.LiquidTheory CondensedDeep
namespace CondensedDeepExt

variable {M : LightCondAb}

lemma scalar_iso_of_rational_end (e : ℚ ≃+* End M) (n : ℕ) (hn : n ≠ 0) :
    IsIso (n • 𝟙 M) := by
  let u := e (1 / n)
  have hu : n • u = (1 : End M) := by
    unfold u
    rw [← map_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast hn), map_one]
  have h : n • u.asHom = 𝟙 M :=
    (map_nsmul End.addEquiv n u).symm.trans (congrArg End.addEquiv hu)
  exact ⟨u.asHom, by rw [Preadditive.nsmul_comp, Category.id_comp, h],
    by rw [Preadditive.comp_nsmul, Category.comp_id, h]⟩

theorem rational_mul_iso (n : ℕ) (hn : n ≠ 0) : IsIso (n • 𝟙 (disc ℚ)) :=
  scalar_iso_of_rational_end (rationalRingOfAdd
    (End.addEquiv.trans ((rationalHom rational_scalable).trans (pointDiscrete ℚ)))) n hn

theorem quotient_mul_iso (n : ℕ) (hn : n ≠ 0) : IsIso (n • 𝟙 AdelicQuotient) :=
  scalar_iso_of_rational_end quotientEndRing n hn

lemma scalar_sequence_iso {S : ShortComplex LightCondAb} (h : S.ShortExact) (n : ℕ)
    (hf : IsIso (n • 𝟙 S.X₁)) (hg : IsIso (n • 𝟙 S.X₃)) : IsIso (n • 𝟙 S.X₂) := by
  let f : S ⟶ S := ShortComplex.homMk (n • 𝟙 _) (n • 𝟙 _) (n • 𝟙 _)
    (by rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.comp_id, Category.id_comp])
    (by rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.comp_id, Category.id_comp])
  exact ShortComplex.isIso₂_of_shortExact_of_isIso₁₃' f h h hf hg

theorem adele_mul_iso (n : ℕ) (hn : n ≠ 0) : IsIso (n • 𝟙 FiniteAdeles) :=
  scalar_sequence_iso adele_exact_q n (rational_mul_iso n hn) (quotient_mul_iso n hn)

def adeleDivide (n : ℕ) : FiniteAdeles ⟶ FiniteAdeles :=
  @CategoryTheory.inv _ _ _ _ (factorialBase n • 𝟙 FiniteAdeles) (adele_mul_iso _ (factorial_ne n))

def adeleStage : ℕ → (ProfiniteIntegers ⟶ FiniteAdeles)
  | 0 => adeleFromH
  | n+1 => adeleStage n ≫ adeleDivide n

lemma adele_stage_step (n : ℕ) :
    adeleStage n = factorialBase n • adeleStage (n+1) := by
  have h := adele_mul_iso _ (factorial_ne n)
  have e : adeleDivide n ≫ (factorialBase n • 𝟙 FiniteAdeles) = 𝟙 _ :=
    IsIso.inv_hom_id _
  rw [adeleStage, ← Category.comp_id (adeleStage n ≫ _), ← Preadditive.comp_nsmul,
    Category.assoc, e, Category.comp_id]

lemma adeleStage_diagonal (n : ℕ) :
    diagonal factorialBase ≫ adeleStage n = unitDiscrete.hom ≫ rationalStage n ≫ adeleFromQ := by
  induction n with
  | zero =>
    rw [adeleStage, adele_square, rationalStage, summand_zero_rational, adeleUnit, Category.assoc]
  | succ n ih =>
    have h := adele_mul_iso _ (factorial_ne n)
    apply (cancel_mono (factorialBase n • 𝟙 FiniteAdeles)).mp
    rw [Preadditive.comp_nsmul, Preadditive.comp_nsmul, Category.comp_id, Category.comp_id,
      ← Preadditive.comp_nsmul, ← adele_stage_step, ih, ← Preadditive.comp_nsmul,
      ← Preadditive.nsmul_comp, ← rational_stage_step]

lemma diagonal_and_scalar {f g : ProfiniteIntegers ⟶ M} {n : ℕ} (hn : n ≠ 0)
    (he : n • f = n • g) (hd : diagonal factorialBase ≫ f = diagonal factorialBase ≫ g) :
    f = g := by
  have h := diagonal_sequence factorial_lower
  have hE := h.epi_g
  have hk : diagonal factorialBase ≫ (f - g) = 0 := by
    rw [Preadditive.comp_sub, hd, sub_self]
  let u : AdelicQuotient ⟶ M := h.exact.desc (f - g) hk
  have hu : modDiagonal factorialBase ≫ u = f - g := h.exact.g_desc _ hk
  have hq := quotient_mul_iso n hn
  have hep : Epi (modDiagonal factorialBase) := hE
  have hz : u = 0 := by
    apply (cancel_epi (n • 𝟙 AdelicQuotient)).mp
    apply (cancel_epi (modDiagonal factorialBase)).mp
    rw [comp_zero, comp_zero, Preadditive.nsmul_comp, Category.id_comp,
      Preadditive.comp_nsmul, hu, smul_sub, he, sub_self]
  exact sub_eq_zero.mp (by rw [← hu, hz, comp_zero])

theorem adele_colimit (x : ℕ → (ProfiniteIntegers ⟶ M))
    (hx : ∀ n, x n = factorialBase n • x (n+1)) :
    ∃! f : FiniteAdeles ⟶ M, ∀ n, adeleStage n ≫ f = x n := by
  let y := fun n => unitDiscrete.inv ≫ diagonal factorialBase ≫ x n
  have hy (n : ℕ) : y n = factorialBase n • y (n+1) := by
    unfold y
    rw [hx n, Preadditive.comp_nsmul, Preadditive.comp_nsmul]
  obtain ⟨v, hv, _⟩ := rational_colimit y hy
  have hv' (n : ℕ) : unitDiscrete.hom ≫ rationalStage n ≫ v = diagonal factorialBase ≫ x n := by
    rw [hv]
    exact unitDiscrete.hom_inv_id_assoc _
  have he : diagonal factorialBase ≫ x 0 = adeleUnit ≫ v := by
    rw [← hv' 0, rationalStage, summand_zero_rational, adeleUnit, Category.assoc]
  let g : FiniteAdeles ⟶ M := pushout.desc (x 0) v he
  have hg : adeleFromQ ≫ g = v := pushout.inr_desc _ _ _
  have hh : adeleFromH ≫ g = x 0 := pushout.inl_desc _ _ _
  refine ⟨g, ?_, ?_⟩
  · intro n
    induction n with
    | zero => exact hh
    | succ n ih =>
      apply diagonal_and_scalar (factorial_ne n)
      · rw [← Preadditive.nsmul_comp, ← adele_stage_step, ih, ← hx]
      · rw [← Category.assoc, adeleStage_diagonal, Category.assoc, Category.assoc, hg, hv']
  · intro f hf
    apply pushout.hom_ext
    · exact (hf 0).trans hh.symm
    · apply rational_stage_ext
      intro n
      apply (cancel_epi unitDiscrete.hom).mp
      change unitDiscrete.hom ≫ rationalStage n ≫ adeleFromQ ≫ f =
        unitDiscrete.hom ≫ rationalStage n ≫ adeleFromQ ≫ g
      rw [hg, hv', ← Category.assoc (rationalStage n), ← Category.assoc unitDiscrete.hom,
        ← adeleStage_diagonal, Category.assoc, hf]

end CondensedDeepExt
