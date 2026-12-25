import CondensedDeepExt.CrtAdele
import CondensedDeepExt.HomTorsion

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open MonoidalCategory LiquidNullSequence DerivedCondensed.Light
open CondensedAnalytic.LiquidTheory CondensedDeep
open scoped TensorProduct
namespace CondensedDeepExt

variable {M : LightCondAb}

lemma scalable_middle {S : ShortComplex LightCondAb} (hs : S.ShortExact)
    (hf : Scalable S.X₁) (hg : Scalable S.X₃) : Scalable S.X₂ := by
  have := hs.mono_f
  have := hs.epi_g
  have := point_projective
  intro n hn
  have h₁ := hf n hn
  have h₃ := hg n hn
  constructor
  · intro x y h
    dsimp only at h
    have he : (x-y) ≫ S.g = 0 := by
      rw [Preadditive.sub_comp, sub_eq_zero]
      apply h₃.injective
      change n • (x ≫ S.g) = n • (y ≫ S.g)
      rw [← Preadditive.nsmul_comp, ← Preadditive.nsmul_comp, h]
    let z := hs.exact.lift (x-y) he
    have hz : z ≫ S.f = x-y := hs.exact.lift_f _ _
    have hu : z = 0 := by
      apply h₁.injective
      change n • z = n • (0 : Fr Point ⟶ S.X₁)
      apply (cancel_mono S.f).mp
      rw [smul_zero, zero_comp, Preadditive.nsmul_comp, hz, smul_sub, h, sub_self]
    rw [hu,zero_comp] at hz
    exact sub_eq_zero.mp hz.symm
  · intro x
    obtain ⟨y,hy⟩ := h₃.surjective (x ≫ S.g)
    dsimp only at hy
    let z := Projective.factorThru y S.g
    have he : (x - n • z) ≫ S.g = 0 := by
      rw [Preadditive.sub_comp, Preadditive.nsmul_comp, Projective.factorThru_comp, hy,
        sub_self]
    obtain ⟨w,hw⟩ := h₁.surjective (hs.exact.lift _ he)
    dsimp only at hw
    refine ⟨w ≫ S.f + z, ?_⟩
    change n • (w ≫ S.f + z) = x
    rw [smul_add, ← Preadditive.nsmul_comp, hw, hs.exact.lift_f, sub_add_cancel]

theorem adele_scalable : Scalable FiniteAdeles :=
  scalable_middle adele_exact_q rational_scalable quotient_scalable

theorem torsion_rational_orthogonal (h : Scalable M) (n : ℕ) :
    Subsingleton (Ext.{0} (disc RatModInt) M n) := by
  have := ratMod_exact.epi_g
  match n with
  | 0 =>
    apply zero_degree
    constructor
    intro x y
    apply (cancel_epi ratModSequence.g).mp
    apply (rationalEvaluation h).injective
    change ratModSequence.f ≫ ratModSequence.g ≫ x = ratModSequence.f ≫ ratModSequence.g ≫ y
    rw [← Category.assoc,← Category.assoc,ratModSequence.zero,zero_comp,zero_comp]
  | 1 =>
    have hz (x : Ext.{0} (disc RatModInt) M 1) : x = 0 := by
      obtain ⟨u,hu⟩ := Ext.contravariant_sequence_exact₃ ratMod_exact M x
        ((rationalExt h 0).elim _ _) (show 1+0=1 from rfl)
      obtain ⟨f,rfl⟩ := (Ext.mk₀_bijective _ _).surjective u
      obtain ⟨g,hg⟩ := (rationalEvaluation h).surjective f
      change ratModSequence.f ≫ g = f at hg
      rw [← hu, ← hg, ← Ext.mk₀_comp_mk₀]
      exact ratMod_exact.extClass_comp_assoc (Ext.mk₀ g)
    exact ⟨fun x y => (hz x).trans (hz y).symm⟩
  | k+2 =>
    have hz (x : Ext.{0} (disc RatModInt) M (k+2)) : x = 0 := by
      obtain ⟨u,hu⟩ := Ext.contravariant_sequence_exact₃ ratMod_exact M x
        ((rationalExt h (k+1)).elim _ _) (by omega : 1+(k+1)=k+2)
      rw [← hu,(integerExt M k).elim u 0, Ext.comp_zero]
    exact ⟨fun x y => (hz x).trans (hz y).symm⟩

def adeleRestriction (h : Scalable M) (n : ℕ) :
    Ext.{0} FiniteAdeles M n ≃+ Ext.{0} ProfiniteIntegers M n :=
  restrictExt adele_exact_h (torsion_rational_orthogonal h) n

theorem quotient_adele_orthogonal (n : ℕ) :
    Subsingleton (Ext.{0} AdelicQuotient FiniteAdeles n) :=
  vanish_target_middle adele_exact_h (quotient_completion_orthogonal factorial_lower n)
    (quotient_torsion_ext n)

def profiniteAdeleGraded (n : ℕ) :
    Ext.{0} ProfiniteIntegers FiniteAdeles n ≃+ Ext.{0} (𝟙_ LightCondAb) FiniteAdeles n :=
  restrictExt (diagonal_sequence factorial_lower) quotient_adele_orthogonal n

def profiniteQuotientGraded (n : ℕ) :
    Ext.{0} ProfiniteIntegers AdelicQuotient n ≃+ Ext.{0} ProfiniteIntegers FiniteAdeles n :=
  (projectExt adele_exact_q profinite_rational_ext n).symm

theorem adele_completion_orthogonal {w : ℕ → ℕ} (hw : ∀ i, 2 ≤ w i) (n : ℕ) :
    Subsingleton (Ext.{0} FiniteAdeles (Completion w) n) := by
  refine vanish_source_middle adele_exact_q ?_ (quotient_completion_orthogonal hw n)
  cases n with
  | zero => exact zero_degree (rational_completion_hom hw)
  | succ n => exact rational_completion_ext hw n

theorem adele_integer_hom : Subsingleton (FiniteAdeles ⟶ disc ℤ) := by
  have h : Subsingleton (Ext.{0} FiniteAdeles (disc ℤ) 0) :=
    vanish_source_middle adele_exact_q (zero_degree rational_integer_hom)
      (zero_degree (hom_circle_zero _ _))
  exact Ext.addEquiv₀.symm.toEquiv.subsingleton

theorem adele_integer_high (n : ℕ) :
    Subsingleton (Ext.{0} FiniteAdeles (disc ℤ) (n+2)) :=
  vanish_source_middle adele_exact_q (rational_high _ n)
    (presented_ext_high (tower_mono factorial_lower) (disc_solid ℤ) n)

end CondensedDeepExt
