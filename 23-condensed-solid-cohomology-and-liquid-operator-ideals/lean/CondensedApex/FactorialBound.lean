import CondensedApex.Bounded
import CondensedApex.FactorialDual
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

open CondensedApex.Field

def AllOrders (X : A) := CompleteWeights factorialBase X

lemma all_orders : AllOrders H := by
  have := complete factorial_lower
  intro V
  let e := projections V H
  rw [← Function.Bijective.of_comp_iff _ e.bijective]
  have hi := (isIso_iff_yoneda_map_bijective _).mp this V
  convert e.bijective.comp hi using 1 <;> try rfl
  funext f i
  change f ≫ coord _ i - factorialBase i • (f ≫ coord _ (i+1)) =
    (f ≫ assemble _) ≫ coord _ i
  rw [Category.assoc,assemble_coord,Preadditive.comp_sub,Preadditive.comp_nsmul]

lemma null_all_orders (h : AllOrders X) : AllOrders (cZero X) := by
  intro V
  let e := (ihom.adjunction (nullSeqQuotientMod ℤ)).homAddEquiv V X
  let a := AddEquiv.piCongrRight fun _ : ℕ => e
  apply Internal.bij_square _ _ a.toEquiv a.toEquiv _ (h _)
  intro u
  funext i
  exact (e.map_sub _ _).trans (congrArg (e (u i) - ·) (map_nsmul e _ _))

theorem bounded_map {G : Type} [AddCommGroup G] (hx : AllOrders X) (u : X ⟶ disc G) :
    ∃ d : ℕ, d ≠ 0 ∧ d • u = 0 := by
  obtain ⟨i,hi⟩ := weighted_bound hx u
  refine ⟨_,?_,hi⟩
  rw [Carry.interval_factorial]
  have k (j : ℕ) : (0+2).ascFactorial j ≠ 0 := by
    induction j with
    | zero => exact one_ne_zero
    | succ j ih =>
      rw [Nat.ascFactorial_succ]
      exact mul_ne_zero (by omega) ih
  exact k i

open scoped TensorProduct

lemma zero_tensor (x : RatModInt ⊗[ℤ] Terms ℚ) : x = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    let t := (LinearMap.toSpanSingleton ℚ (Terms ℚ) b).restrictScalars ℤ
    have hb : t 1 = b := one_smul ℚ b
    have e := congrArg (TensorProduct.map t (LinearMap.id (R := ℤ) (M := RatModInt)))
      (torsion_tensor_zero ((1 : ℚ) ⊗ₜ[ℤ] a))
    rw [TensorProduct.map_tmul,hb,LinearMap.id_apply,map_zero] at e
    have f := congrArg (TensorProduct.comm ℤ _ _) e
    rwa [TensorProduct.comm_tmul,map_zero] at f
  | add x y ih ij => rw [ih,ij,add_zero]

lemma no_functional : Subsingleton (H ⟶ disc (Terms ℚ)) := by
  have hk (f : H ⟶ disc (Terms ℚ)) : f = 0 := by
    obtain ⟨d,hd,hf⟩ := bounded_map all_orders f
    apply discrete_test
    intro u
    have a := congrArg (u ≫ ·) hf
    rw [Preadditive.comp_nsmul,comp_zero] at a
    have b := congrArg (readLC Point) a
    rw [map_nsmul,map_zero] at b
    have e := DFunLike.congr_fun b PUnit.unit
    rw [LocallyConstant.smul_apply] at e
    apply Finsupp.ext
    intro i
    have s := DFunLike.congr_fun e i
    change d • (readLC Point (u ≫ f) PUnit.unit i) = (0 : ℚ) at s
    rw [nsmul_eq_mul] at s
    exact (mul_eq_zero.mp s).resolve_left (by exact_mod_cast hd)
  exact ⟨fun _ _ => (hk _).trans (hk _).symm⟩

theorem discrete_orthogonal : NullExt H (disc (Terms ℚ)) := by
  intro n
  match n with
  | 0 => exact zero_degree no_functional
  | 1 =>
    let e := ext_profinite_discrete (Terms ℚ)
    exact ⟨fun x y => e.injective ((zero_tensor _).trans (zero_tensor _).symm)⟩
  | n+2 => exact presented_ext_high (radix_mono factorial_lower) (disc_solid _) n

end CondensedApex.Adelic
