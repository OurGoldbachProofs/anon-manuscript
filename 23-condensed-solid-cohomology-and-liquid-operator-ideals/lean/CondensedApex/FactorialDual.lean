import CondensedApex.Adelic
import CondensedFrontier.InternalSum
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier
namespace CondensedApex.Adelic
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
open CondensedAnalytic.LiquidTheory CategoryTheory.Abelian
open CondensedDeepExt.Solid hiding coord assemble assemble_coord
open CondensedFrontier.Internal DetectionAPI
attribute [local instance] HasDerivedCategory.standard copies_limits copies_colimits power_add
local notation "U" => D₀ ProdZ
local notation "H" => ProfiniteIntegers
variable {X Y : A} {w : ℕ → ℕ}

/-- Orthogonality for every radix completion using a single varying denominator. -/
def weighted : powerFunctor ⟶ powerFunctor where
  app M := assemble fun i => coord M i - factorialBase i • coord M (i+1)
  naturality M N f := by
    apply Pi.hom_ext
    intro i
    change _ ≫ coord N i = _ ≫ coord N i
    simp only [Category.assoc,assemble_coord,power_coord,Preadditive.comp_sub,
      Preadditive.comp_nsmul]
    rw [← Category.assoc,assemble_coord,Preadditive.sub_comp,Preadditive.nsmul_comp]

theorem complete (hw : ∀ i, 2 ≤ w i) : IsIso (weighted.app (Completion w)) := by
  apply SolidDerivedAPI.iso_of_free_tests
  intro T
  apply (CategoryTheory.isIso_iff_bijective _).mpr
  change Function.Bijective (fun g : LiquidNullSequence.Free T ⟶ productSpace (Completion w) => g ≫ weighted.app (Completion w))
  let e := projections (LiquidNullSequence.Free T) (Completion w)
  rw [← Function.Bijective.of_comp_iff' e.bijective]
  convert (Carry.factorial_general T hw).comp e.bijective using 1
  funext f i
  change (f ≫ assemble _) ≫ coord _ i =
    f ≫ coord _ i - factorialBase i • (f ≫ coord _ (i+1))
  rw [Category.assoc,assemble_coord,Preadditive.comp_sub,Preadditive.comp_nsmul]

def Divisible (X : A) := ∀ i : ℕ, IsIso (factorialBase i • 𝟙 X)

theorem orthogonal (hw : ∀ i, 2 ≤ w i) (hx : Divisible X) :
    NullExt X (Completion w) := by
  let v : ℕ → (X ⟶ X) := Nat.rec (𝟙 X) fun i t =>
    have := hx i
    t ≫ inv (factorialBase i • 𝟙 X)
  refine detection powerFunctor weighted (projection 0) (assemble v)
    (assemble_coord v 0) ?_ (complete hw)
  apply Pi.hom_ext
  intro i
  change (assemble v ≫ assemble _) ≫ coord X i = 0 ≫ coord X i
  rw [Category.assoc,assemble_coord,Preadditive.comp_sub,Preadditive.comp_nsmul,
    assemble_coord,assemble_coord,zero_comp,sub_eq_zero]
  have := hx i
  have hv : v (i+1) ≫ (factorialBase i • 𝟙 X) = v i := by
    change (v i ≫ inv _) ≫ _ = _
    rw [Category.assoc,IsIso.inv_hom_id,Category.comp_id]
  rwa [Preadditive.comp_nsmul,Category.comp_id,eq_comm] at hv

lemma divisible_null : Divisible (cZero AdelicQuotient) :=
  fun i => functor_scalar Null _ (quotient_mul_iso _ (factorial_ne i))

def toFree (n : ℕ) : Ext.{0} integers H n ≃+ Ext.{0} integerSum H n :=
  (restrictExt ((diagonal_sequence factorial_lower).map_of_exact Null)
    (orthogonal factorial_lower divisible_null) n).trans (extSourceIso _ finiteUnit.symm _)

def readHom : (integers ⟶ H) ≃+ (integerSum ⟶ H) :=
  Ext.addEquiv₀.symm.trans ((toFree 0).trans Ext.addEquiv₀)

theorem dual_profinite : SingleHom integers H 0 (ℕ → Points H) := by
  refine (pure_zero (readHom.trans (telescopeCoordinates _)) ?_).single
  intro n
  have := integer_sum_projective
  have := Ext.subsingleton_of_projective.{0} integerSum H n
  exact (toFree (n+1)).toEquiv.subsingleton

end CondensedApex.Adelic
